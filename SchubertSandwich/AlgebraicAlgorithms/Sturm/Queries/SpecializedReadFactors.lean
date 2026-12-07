import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Variation

/-! # Factored Sturm endpoint signs and their zero padding -/

namespace RelativizedClasses

open PolynomialSystems Polynomial
open scoped BigOperators

/-- Convert a multiplicative sign to the optional sign used by variation. -/
def sturmOptionalSign : SignType → Option Bool
  | .zero => none
  | .neg => some false
  | .pos => some true

/-- Encoding the sign of a real number as an optional sign gives its evaluation sign. -/
theorem sturmOptionalSign_evaluation (x : ℝ) :
    sturmOptionalSign (SignType.sign x) = evaluationSign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp only [sign_neg h, sturmOptionalSign, evaluationSign, ite_eq_right h.ne,
    decide_eq_false h.not_gt]
  · simp [sturmOptionalSign, evaluationSign]
  · simp only [sign_pos h, sturmOptionalSign, evaluationSign, ite_eq_right h.ne', decide_eq_true h]

/-- The negative endpoint flips exactly the leading signs of odd-degree rows. -/
def sturmParitySign (negative : Bool) (degree : ℕ) : SignType :=
  if negative && decide (degree % 2 = 1) then .neg else .pos

/-- At the negative endpoint the parity sign is the sign of minus one raised to the degree. At the
positive endpoint it is positive. -/
theorem sturmParitySign_spec (negative : Bool) (degree : ℕ) :
    sturmParitySign negative degree =
      SignType.sign (if negative then (-1 : ℝ) ^ degree else 1) := by
  cases negative with
  | false => simp [sturmParitySign]
  | true =>
    have h : degree = degree % 2 + 2 * (degree / 2) := (Nat.mod_add_div _ _).symm
    have hp : (-1 : ℝ) ^ degree = (-1) ^ (degree % 2) := by
      conv_lhs => rw [h]
      rw [pow_add, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow, mul_one]
    rw [ite_eq_left rfl, hp]
    have hd : degree % 2 = 0 ∨ degree % 2 = 1 := by omega
    rcases hd with h0 | h1
    · simp [sturmParitySign, h0]
    · simp [sturmParitySign, h1]

/-- The leading sign at a position is the product of its own parity chain. -/
def sturmLeadingSign (left right : SignType) (factor : ℕ → SignType) (i : ℕ) : SignType :=
  (if i % 2 = 0 then left else right) * ∏ k ∈ Finset.range (i / 2), factor (2 * k + i % 2)

/-- The two endpoint lists omit positions after the active degrees. -/
def sturmEndpointFeed {N : ℕ} (degrees : List ℕ) (left right : SignType)
    (factor : ℕ → SignType) (negative : Bool) (i : Fin N) : Option Bool :=
  if i.val < degrees.length then
    sturmOptionalSign (sturmParitySign negative (degrees.getD i.val 0) * sturmLeadingSign left
      right factor i.val)
  else none

private theorem sturmSymbolicEndpoint_sign {R : Type*} [CommRing R] (f : R →+* ℝ)
    (a b : SymbolicSturmRow R) (m n : ℕ) (degrees : List ℕ) (negative : Bool) (i : ℕ) :
    SignType.sign (f (a.endpointTest b m n degrees negative i)) =
      sturmParitySign negative (degrees.getD i 0) *
        sturmLeadingSign (SignType.sign (f (a.coefficientSign m))) (SignType.sign (f
          (b.coefficientSign n)))
          (fun j => SignType.sign (f (a.localLeadingTest b m n degrees j))) i := by
  unfold SymbolicSturmRow.endpointTest
  rw [map_mul, sign_mul, sturmParitySign_spec]
  have hi : f (if negative then (-1) ^ degrees.getD i 0 else 1) =
      (if negative then (-1 : ℝ) ^ degrees.getD i 0 else 1) := by
    cases negative <;> simp
  rw [hi, SymbolicSturmRow.leadingTest_sign_factors]
  unfold sturmLeadingSign
  by_cases h : i % 2 = 0 <;> simp only [h, ite_true, ite_false]

/-- Padding a symbolic endpoint list with zero signs leaves its variation unchanged. -/
theorem sturmEndpointFeed_variation {R : Type*} [CommRing R] (f : R →+* ℝ)
    (a b : SymbolicSturmRow R) (m n : ℕ) (degrees : List ℕ) (negative : Bool) {N : ℕ}
    (hN : degrees.length ≤ N) :
    let left := SignType.sign (f (a.coefficientSign m))
    let right := SignType.sign (f (b.coefficientSign n))
    let factor := fun i => SignType.sign (f (a.localLeadingTest b m n degrees i))
    signVariation (List.ofFn (sturmEndpointFeed (N := N) degrees left right factor negative)) =
      signVariation (SymbolicSturmRow.endpointSigns (evaluationSign ∘ f) a b m n degrees
        negative) := by
  intro left right factor
  let l := SymbolicSturmRow.endpointSigns (evaluationSign ∘ f) a b m n degrees negative
  have hlen : l.length = degrees.length := List.length_ofFn
  have hpad : List.ofFn (sturmEndpointFeed (N := N) degrees left right factor negative) =
      l ++ List.replicate (N - degrees.length) none := by
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_append, List.length_replicate, hlen]
      omega
    · intro i hi hj
      rw [List.getElem_ofFn, sturmEndpointFeed]
      by_cases h : i < degrees.length
      · rw [ite_eq_left h, List.getElem_append_left (hlen.symm ▸ h)]
        change _ = (List.ofFn fun j : Fin degrees.length =>
          evaluationSign (f (a.endpointTest b m n degrees negative j.val)))[i]'(by
            simpa only [List.length_ofFn] using h)
        rw [List.getElem_ofFn, ← sturmOptionalSign_evaluation,
          sturmSymbolicEndpoint_sign]
      · rw [ite_eq_right h, List.getElem_append_right (by omega), List.getElem_replicate]
  rw [hpad, signVariation, signVariation, List.filterMap_append,
    List.filterMap_replicate_of_none (rfl : id (none : Option Bool) = none), List.append_nil]

end RelativizedClasses
