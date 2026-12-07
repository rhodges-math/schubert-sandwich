import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Dispatch
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Star
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.CramerCapacity
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity

/-! # Tests layer: the Sturm core schedule and its semantics

`sturmCore q size` loads `remainderPairBits P Q`, routes it to `remainderPairBits (P + X^m Q) Q`
with `m = size + 1` (`sturmStar`), and runs `sturmDispatch q (3 * size + 1) m`. Its two output words
are the Sturm variations of `(P, Q)` at `t = 0, 1` (`sturmCore_eval`) whenever the word size
exceeds `sturmBudget size bits`.
-/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Words `i ≥ m` of the first operand read word `i - m` of the second. -/
def sturmStarGate (q m w : ℕ) : AddressedGate :=
  if w < 2 ^ q * 2 ^ q ∧ m ≤ w / 2 ^ q then
    .copy (2 ^ q * 2 ^ q + ((w / 2 ^ q - m) * 2 ^ q + w % 2 ^ q))
  else .copy w

/-- The Sturm core. -/
abbrev sturmCore (q size : ℕ) : LayerSchedule :=
  (bitSource (sturmPairLiterals q)).routeInto (sturmDispatch q (3 * size + 1) (size + 1))
    (sturmStarGate q (size + 1))

/-- The word budget. -/
def sturmBudget (size bits : ℕ) : ℕ := 3 * size + 10 + remainderNumeratorBits (3 * size + 1) bits

/-! ## Loaded words -/

/-- The first plane of a packed polynomial pair encodes the first polynomial's coefficient bits. -/
theorem remainderPairBits_fst {q : ℕ} (X Y : ℤ[X]) (i b : Fin (2 ^ q)) :
    remainderPairBits X Y ⟨i.val * 2 ^ q + b.val, by
      have := block_address_lt i b; change _ < 2 * (2 ^ q * 2 ^ q); omega⟩ =
      modularBit ((X.coeff i.val : ℤ) : Word q) b := by
  exact (bitSource_contents (remainderPairBits X Y) _).symm.trans (remainderPairBits_first
    (q := q) X Y i b)

/-- The second plane of a packed polynomial pair encodes the second polynomial's coefficient
bits. -/
theorem remainderPairBits_snd {q : ℕ} (X Y : ℤ[X]) (i b : Fin (2 ^ q)) :
    remainderPairBits X Y ⟨2 ^ q * 2 ^ q + (i.val * 2 ^ q + b.val), by
      have := block_address_lt i b; change _ < 2 * (2 ^ q * 2 ^ q); omega⟩ =
      modularBit ((Y.coeff i.val : ℤ) : Word q) b := by
  have h := bitSource_carryInputs_second (polynomialPrefixBits (X.map (Int.castRingHom (Word q))))
    (polynomialPrefixBits (Y.map (Int.castRingHom (Word q)))) (polynomialPrefixAddress i b)
  rw [polynomialPrefixBits_at, coeff_map] at h
  exact (bitSource_contents (remainderPairBits X Y) _).symm.trans h

/-- The star route loads the shifted head. -/
theorem sturmStar_route {q m : ℕ} (P Q : ℤ[X]) (hP : P.natDegree < m) :
    (fun i : Fin (sturmPairLiterals q) => (sturmStarGate q m i.val).eval
      ((bitSource (sturmPairLiterals q)).contents (remainderPairBits P Q) 0)) =
      remainderPairBits (sturmStar P Q m) Q := by
  funext w
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  have hread (v : Fin (sturmPairLiterals q)) :
      (bitSource (sturmPairLiterals q)).contents (remainderPairBits P Q) 0 v.val =
        remainderPairBits P Q v := bitSource_contents _ v
  by_cases hw : w.val < 2 ^ q * 2 ^ q
  · have hi : w.val / 2 ^ q < 2 ^ q := (Nat.div_lt_iff_lt_mul hn).mpr hw
    let i : Fin (2 ^ q) := ⟨w.val / 2 ^ q, hi⟩
    let b : Fin (2 ^ q) := ⟨w.val % 2 ^ q, Nat.mod_lt _ hn⟩
    have he : w = ⟨i.val * 2 ^ q + b.val, by
        have := block_address_lt i b; change _ < 2 * (2 ^ q * 2 ^ q); omega⟩ :=
      Fin.ext (Nat.div_add_mod' w.val (2 ^ q)).symm
    by_cases hm : m ≤ w.val / 2 ^ q
    · unfold sturmStarGate
      rw [ite_eq_left ⟨hw, hm⟩, AddressedGate.eval]
      let i' : Fin (2 ^ q) := ⟨w.val / 2 ^ q - m, by omega⟩
      have h1 := hread ⟨2 ^ q * 2 ^ q + (i'.val * 2 ^ q + b.val), by
        have := block_address_lt i' b; change _ < 2 * (2 ^ q * 2 ^ q); omega⟩
      refine h1.trans ?_
      rw [remainderPairBits_snd P Q i' b, he, remainderPairBits_fst,
        sturmStar_coeff_ge hP hm]
    · unfold sturmStarGate
      rw [ite_eq_right (fun h => hm h.2), AddressedGate.eval, hread w, he, remainderPairBits_fst,
        remainderPairBits_fst, sturmStar_coeff_lt (by change w.val / 2 ^ q < m; omega)]
  · unfold sturmStarGate
    rw [ite_eq_right (fun h => hw h.1), AddressedGate.eval, hread w]
    unfold remainderPairBits carryInputs
    rw [dite_eq_right hw, dite_eq_right hw]

/-! ## Word fits -/

section Fits

variable {q size bits : ℕ} {P Q : ℤ[X]}

private theorem fits_of_le {B x : ℕ} {v : ℤ} (hB : B + 1 < 2 ^ q) (hx : x ≤ B) (hv : |v| ≤ 2 ^ x) :
    signedWordFits (2 ^ q) v :=
  signedWordFits_of_abs_le hB (hv.trans (pow_le_pow_right₀ (by decide) hx))

/-- Shifting the second polynomial above the first preserves the common coefficient bound. -/
theorem sturmStar_coeff_bound (hP : P.natDegree ≤ size) (hPb : ∀ j, |P.coeff j| ≤ (2 : ℤ) ^ bits)
    (hQb : ∀ j, |Q.coeff j| ≤ (2 : ℤ) ^ bits) (k : ℕ) :
    |(sturmStar P Q (size + 1)).coeff k| ≤ (2 : ℤ) ^ bits := by
  by_cases hk : size + 1 ≤ k
  · rw [sturmStar_coeff_ge (by omega) hk]
    exact hQb _
  · rw [sturmStar_coeff_lt (by omega)]
    exact hPb k

private theorem abs_sum_range_le {f : ℕ → ℤ} {n c : ℕ} (h : ∀ k, |f k| ≤ (2 : ℤ) ^ c) :
    |∑ k ∈ Finset.range n, f k| ≤ (2 : ℤ) ^ (n + c) := by
  calc |∑ k ∈ Finset.range n, f k| ≤ ∑ k ∈ Finset.range n, |f k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, (2 : ℤ) ^ c := Finset.sum_le_sum fun k _ => h k
    _ = (n : ℤ) * 2 ^ c := by simp
    _ ≤ (2 : ℤ) ^ n * 2 ^ c := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Nat.lt_two_pow_self.le
    _ = _ := by rw [pow_add]

/-- All words of every arm row fit. -/
theorem sturmCore_fits (hQ : Q ≠ 0) (hP : P.natDegree ≤ size) (hQd : Q.natDegree ≤ size)
    (hPb : ∀ j, |P.coeff j| ≤ (2 : ℤ) ^ bits) (hQb : ∀ j, |Q.coeff j| ≤ (2 : ℤ) ^ bits)
    (hbud : sturmBudget size bits < 2 ^ q) :
    SturmArmFits q (3 * size + 1) (sturmStar P Q (size + 1)) Q := by
  set S := 3 * size + 1
  set p := sturmStar P Q (size + 1)
  set B := S + 1 + remainderNumeratorBits S bits
  have hB : B + 1 < 2 ^ q := by
    have h1 : B = 3 * size + 1 + 1 + remainderNumeratorBits (3 * size + 1) bits := rfl
    unfold sturmBudget at hbud
    omega
  have hBd : B = S + 1 + remainderNumeratorBits S bits := rfl
  have hNd : remainderNumeratorBits S bits = S + remainderDeterminantBits S bits + bits := rfl
  have hSd : S = 3 * size + 1 := rfl
  have hpb := sturmStar_coeff_bound hP hPb hQb
  have hdeg : p.natDegree = size + 1 + Q.natDegree := sturmStar_natDegree (by omega) hQ
  have hs : p.natDegree + Q.natDegree ≤ S := by omega
  have hdet (j active slot : ℕ) : signedWordFits (2 ^ q) (remainderCramerWordMatrix p Q j active
    slot S).det :=
    fits_of_le hB (by omega)
      (remainderCramerWordMatrix_det_bound j active slot S bits hpb hQb)
  have hnum (j k : ℕ) : |(integerRemainderNumerator p Q j S).coeff k| ≤ (2 : ℤ) ^
    remainderNumeratorBits S bits :=
    integerRemainderNumerator_bound j S bits k hs hpb hQb
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j _
    rw [← cramerWord_last p Q j S _ le_rfl]
    exact hdet _ _ _
  · intro j _
    rw [← coeff_zero_eq_eval_zero]
    exact fits_of_le hB (by omega) (hnum j 0)
  · intro j _
    have hN : (integerRemainderNumerator p Q j S).natDegree < S + 1 := by
      have : (integerRemainderNumerator p Q j S).natDegree ≤ S := by
        rw [natDegree_le_iff_coeff_eq_zero]
        intro k hk
        have hk' : S < k := by exact_mod_cast hk
        exact integerRemainderNumerator_coeff_eq_zero p Q j S k (by omega)
      omega
    rw [eval_eq_sum_range' hN]
    simp only [one_pow, mul_one]
    exact fits_of_le hB le_rfl (abs_sum_range_le (hnum j))
  · intro j _ k _
    exact hdet _ _ _
  · exact fits_of_le hB (by omega) (hpb 0)
  · rw [hdeg, show size + 1 + Q.natDegree - Q.natDegree = size + 1 by omega]
    exact fits_of_le hB (by omega) (abs_sum_range_le hpb)
  · rw [sturmStar_leadingCoeff (by omega) hQ]
    exact fits_of_le hB (by omega) (hQb _)

end Fits

/-! ## Semantics -/

private theorem signVariation_right_zero (P' : ℚ[X]) (x : ℚ) :
    signVariation (orderedSturmSignList P' 0 x) = 0 := by
  unfold orderedSturmSignList
  by_cases h : P' = 0
  · rw [h, sturmSeq_zero_left]; rfl
  · rw [sturmSeq_cons h, sturmSeq_zero_left, List.map_cons, List.map_nil, signVariation_singleton]

private theorem modularBit_zero_nat {q : ℕ} (bit : Fin (2 ^ q)) :
    modularBit (((0 : ℕ) : ℕ) : Word q) bit = false := by
  simp [modularBit]

/-- **The Sturm core.** -/
theorem sturmCore_eval {q size bits : ℕ} (P Q : ℤ[X]) (hP : P.natDegree ≤ size)
    (hQd : Q.natDegree ≤ size) (hPb : ∀ j, |P.coeff j| ≤ (2 : ℤ) ^ bits)
    (hQb : ∀ j, |Q.coeff j| ≤ (2 : ℤ) ^ bits) (hbud : sturmBudget size bits < 2 ^ q)
    (t : Fin 2) (bit : Fin (2 ^ q)) :
    (sturmCore q size).contents (remainderPairBits P Q) (sturmCore q size).depth (t.val * 2
      ^ q + bit.val) =
      modularBit ((signVariation (orderedSturmSignList (P.map (Int.castRingHom ℚ))
        (Q.map (Int.castRingHom ℚ)) (t.val : ℚ)) : ℕ) : Word q) bit := by
  have hq : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; unfold sturmBudget at hbud; simp at hbud
    · exact h
  have hbig : 3 * size + 10 ≤ 2 ^ q := by unfold sturmBudget at hbud; omega
  rw [LayerSchedule.routeInto_contents]
  change (sturmDispatch q (3 * size + 1) (size + 1)).contents (fun i : Fin (sturmPairLiterals q) =>
    (sturmStarGate q (size + 1) i.val).eval ((bitSource (sturmPairLiterals q)).contents
      (remainderPairBits P Q) 0)) _ _ = _
  rw [sturmStar_route P Q (by omega)]
  by_cases hQ : Q = 0
  · subst hQ
    rw [sturmDispatch_zero (sturmStar P 0 (size + 1)) ⟨t.val * 2 ^ q + bit.val, by
      have := bit.isLt; have := t.isLt; interval_cases (t.val) <;> omega⟩]
    rw [Polynomial.map_zero, signVariation_right_zero, modularBit_zero_nat]
  · have hfit := sturmCore_fits hQ hP hQd hPb hQb hbud
    have hdeg := sturmStar_natDegree (P := P) (m := size + 1) (by omega) hQ
    rw [sturmDispatch_run (sturmStar P Q (size + 1)) Q hQ (by omega) (by
      have := hfit.lead
      rwa [sturmStar_leadingCoeff (by omega) hQ] at this) t.isLt bit]
    refine (sturmArm_run_of_eq (sturmStar P Q (size + 1)) Q hdeg (by omega) hq (by omega) (by omega)
      (by omega) (by omega) hfit t.isLt bit).trans ?_
    have hm : (sturmStar P Q (size + 1)).natDegree - Q.natDegree = size + 1 := by omega
    rw [hm, sturmStar_variation P Q (m := size + 1) (by omega) hQ]
    have hhead : ((sturmHeadValue (sturmStar P Q (size + 1)) (size + 1) t.val : ℤ) : ℚ) =
        (P.map (Int.castRingHom ℚ)).eval (t.val : ℚ) := by
      rw [eval_map, show (t.val : ℚ) = Int.castRingHom ℚ (t.val : ℤ) by simp,
        Polynomial.eval₂_hom]
      unfold sturmHeadValue
      rcases t with ⟨_ | _ | _, ht⟩
      · simp only [↓reduceIte]
        rw [sturmStar_eval_zero (by omega)]
        simp
      · rw [ite_eq_right (by simp : ¬ ((⟨0 + 1, ht⟩ : Fin 2).val = 0)), sturmStar_sum (by omega)]
        simp
      · omega
    rw [hhead, show (((t.val : ℤ)) : ℚ) = (t.val : ℚ) by simp]

end RelativizedClasses
