import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.LocalSigns
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.DeterminantQueryOverReals

/-! # Polynomial endpoint sign tests from parity prefix products -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial BigOperators

namespace SymbolicSturmRow

variable {R : Type*} [CommRing R]

/-- One polynomial sign represents the leading sign of the row at the given
index in the decreasing list of active degrees. -/
noncomputable def leadingTest (a b : SymbolicSturmRow R) (m n : ℕ) (degrees : List ℕ)
    (i : ℕ) : R :=
  let parity := i % 2
  let first := if parity = 0 then a.coefficientSign m else b.coefficientSign n
  first * ∏ k ∈ Finset.range (i / 2), a.localLeadingTest b m n degrees (2 * k + parity)

/-- The parity of the row degree flips its sign at the negative endpoint. -/
noncomputable def endpointTest (a b : SymbolicSturmRow R) (m n : ℕ) (degrees : List ℕ)
    (negative : Bool) (i : ℕ) : R :=
  (if negative then (-1) ^ degrees.getD i 0 else 1) * a.leadingTest b m n degrees i

/-- A reader may multiply the signs returned for the individual factors. -/
theorem leadingTest_sign_factors (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (m n : ℕ) (degrees : List ℕ) (i : ℕ) :
    let parity := i % 2
    let first := if parity = 0 then a.coefficientSign m else b.coefficientSign n
    SignType.sign (f (a.leadingTest b m n degrees i)) =
      SignType.sign (f first) * ∏ k ∈ Finset.range (i / 2),
        SignType.sign (f (a.localLeadingTest b m n degrees (2 * k + parity))) := by
  intro parity first
  unfold leadingTest
  rw [map_mul f, sign_mul, map_prod f]
  change _ * (signHom : ℝ →*₀ SignType) _ = _
  rw [map_prod (signHom : ℝ →*₀ SignType)]
  rfl

private theorem evaluationSign_from_sign (x : ℝ) :
    evaluationSign x =
      match SignType.sign x with
      | .neg => some false
      | .zero => none
      | .pos => some true := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp only [sign_neg h, evaluationSign, ite_eq_right h.ne, decide_eq_false h.not_gt]
  · simp [evaluationSign]
  · simp only [sign_pos h, evaluationSign, ite_eq_right h.ne', decide_eq_true h]

/-- Evaluation of the polynomial leading test gives the exact leading sign of the
specified determinant Sturm row. -/
theorem leadingTest_spec (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (hp : a.specialize f ≠ 0) (hq : b.specialize f ≠ 0)
    (hdeg : (b.specialize f).natDegree < (a.specialize f).natDegree)
    (hcop : IsCoprime (a.specialize f) (b.specialize f))
    (i : ℕ) (hi : i < (sturmSeq (a.specialize f) (b.specialize f)).length) :
    let p := a.specialize f
    let q := b.specialize f
    SignType.sign (f (a.leadingTest b p.natDegree q.natDegree (sturmDegreeList p q) i)) =
      SignType.sign ((sturmReconstructedLeading p q).getD i 0) := by
  intro p q
  let rows := (sturmSeq p q).map normalize
  let u := i % 2
  let first := if u = 0 then a.coefficientSign p.natDegree else b.coefficientSign q.natDegree
  let realFirst := if u = 0 then p.leadingCoeff else q.leadingCoeff
  let args := Finset.range (i / 2)
  let test := fun k => a.localLeadingTest b p.natDegree q.natDegree (sturmDegreeList p q)
    (2 * k + u)
  let factor := fun k => ((-(rows.getD (2 * k + u) 0)) % rows.getD (2 * k + u + 1) 0).leadingCoeff
  have hFirst : SignType.sign (f first) = SignType.sign realFirst := by
    by_cases h : u = 0
    · dsimp only [first, realFirst]
      rw [ite_eq_left h, ite_eq_left h, ← sign_specialize_coeff f a _ ha, coeff_natDegree]
    · dsimp only [first, realFirst]
      rw [ite_eq_right h, ite_eq_right h, ← sign_specialize_coeff f b _ hb, coeff_natDegree]
  have hprod : SignType.sign (f (∏ k ∈ args, test k)) =
      SignType.sign (∏ k ∈ args, factor k) := by
    rw [map_prod f]
    change (signHom : ℝ →*₀ SignType) (∏ k ∈ args, f (test k)) =
      (signHom : ℝ →*₀ SignType) (∏ k ∈ args, factor k)
    rw [map_prod (signHom : ℝ →*₀ SignType), map_prod (signHom : ℝ →*₀ SignType)]
    apply Finset.prod_congr rfl
    intro k hk
    have hkN : k < i / 2 := Finset.mem_range.mp hk
    have le : 2 * k + u + 2 ≤ i := by
      have h := Nat.mod_add_div i 2
      dsimp only [u]
      omega
    exact localLeadingTest_spec f a b ha hb hp hq hdeg hcop _ (le.trans_lt hi)
  have hrow : i < rows.length := by simp only [rows, List.length_map]; exact hi
  rw [sturmReconstructedLeading, sturmNormalizedRows_eq hp hq hdeg hcop]
  have hlen : i < (List.ofFn fun j : Fin rows.length =>
      (if j.val % 2 = 0 then p.leadingCoeff else q.leadingCoeff) *
        ∏ k ∈ Finset.range (j.val / 2),
          (-(rows.getD (2 * k + j.val % 2) 0) % rows.getD (2 * k + j.val % 2 + 1)
            0).leadingCoeff).length := by
    rw [List.length_ofFn]
    exact hrow
  change SignType.sign (f (a.leadingTest b p.natDegree q.natDegree (sturmDegreeList p q) i)) =
    SignType.sign ((List.ofFn fun j : Fin rows.length =>
      (if j.val % 2 = 0 then p.leadingCoeff else q.leadingCoeff) *
        ∏ k ∈ Finset.range (j.val / 2),
          (-(rows.getD (2 * k + j.val % 2) 0) % rows.getD (2 * k + j.val % 2 + 1)
            0).leadingCoeff).getD i 0)
  rw [List.getD_eq_getElem _ _ hlen, List.getElem_ofFn]
  change SignType.sign (f (first * ∏ k ∈ args, test k)) =
    SignType.sign (realFirst * ∏ k ∈ args, factor k)
  rw [map_mul f, sign_mul, sign_mul, hFirst, hprod]

/-- These are precisely the signs given to the two endpoint variations. -/
theorem endpointTest_spec (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0)
    (hp : a.specialize f ≠ 0) (hq : b.specialize f ≠ 0)
    (hdeg : (b.specialize f).natDegree < (a.specialize f).natDegree)
    (hcop : IsCoprime (a.specialize f) (b.specialize f))
    (negative : Bool) (i : ℕ) (hi : i < (sturmSeq (a.specialize f) (b.specialize f)).length) :
    let p := a.specialize f
    let q := b.specialize f
    let degrees := sturmDegreeList p q
    let leading := sturmReconstructedLeading p q
    evaluationSign (f (a.endpointTest b p.natDegree q.natDegree degrees negative i)) =
      evaluationSign ((if negative then (-1) ^ degrees.getD i 0 else 1) * leading.getD i 0) := by
  intro p q degrees leading
  have h := leadingTest_spec f a b ha hb hp hq hdeg hcop i hi
  simp only [evaluationSign_from_sign, endpointTest, map_mul, sign_mul]
  have hparity : f (if negative then (-1) ^ degrees.getD i 0 else 1) =
      (if negative then (-1) ^ degrees.getD i 0 else 1 : ℝ) := by
    cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true, map_one, map_pow,
      map_neg]
  rw [hparity, h]

end SymbolicSturmRow

end PolynomialSystems
