import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandRow

/-! # Candidate bank, row math (part A): quotient roots from the integer Cramer numerators

For an integer pair `U` (degree `d`) and `V` (degree `d - 1`), the degree mask below `d` is the
nonvanishing of the integer frame determinant, each present row is the integer numerator divided by
that determinant, and the top row is `normalize U`. The quotient root is therefore a difference of
two ratios of integer coefficients.
-/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private theorem map_natDegree (U : ℤ[X]) : (U.map (Int.castRingHom ℚ)).natDegree = U.natDegree :=
  natDegree_map_eq_of_injective Int.cast_injective U

private theorem count_le (U V : ℤ[X]) {d k : ℕ} (hU : U.natDegree = d) (hV : V.natDegree = d - 1) :
    remainderCoefficientCount (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) k
      ≤ 2 * d := by
  simp only [remainderCoefficientCount, map_natDegree, hU, hV]
  omega

private theorem mask_lt (U V : ℤ[X]) {d k : ℕ} (hU : U.natDegree = d) (hV : V.natDegree = d - 1)
    (hk : k < d) :
    sturmDegreeMask (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) k =
      decide ((integerRemainderFrame U V k (2 * d)).det ≠ 0) := by
  have hu := map_natDegree U
  have hv := map_natDegree V
  unfold sturmDegreeMask
  rw [ite_eq_right (by omega : k ≠ (U.map (Int.castRingHom ℚ)).natDegree),
    ite_eq_left (by omega : k ≤ (V.map (Int.castRingHom ℚ)).natDegree)]
  exact decide_eq_decide.mpr (integerRemainderFrame_det_ne_zero_iff U V k (2 * d) (count_le
    U V hU hV)).symm

private theorem mask_top (U V : ℤ[X]) {d : ℕ} (hU : U.natDegree = d) :
    sturmDegreeMask (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) d = true := by
  unfold sturmDegreeMask
  rw [ite_eq_left (by rw [map_natDegree, hU])]

private theorem row_facts (U V : ℤ[X]) {d k : ℕ} (hU : U.natDegree = d) (hV : V.natDegree = d - 1)
    (hk : k < d) (hdet : (integerRemainderFrame U V k (2 * d)).det ≠ 0) :
    (remainderMonicPolynomial (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ))
      k).IsMonicOfDegree k ∧
    ∀ i, ((integerRemainderNumerator U V k (2 * d)).coeff i : ℚ) =
      ((integerRemainderFrame U V k (2 * d)).det : ℚ) *
        (remainderMonicPolynomial (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ))
          k).coeff i := by
  have hu := map_natDegree U
  have hv := map_natDegree V
  have hcount := count_le U V (k := k) hU hV
  have hSyl : (remainderSylvesterMatrix (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom
    ℚ)) k).det ≠ 0 :=
    (integerRemainderFrame_det_ne_zero_iff U V k (2 * d) hcount).mp hdet
  refine ⟨remainderMonicPolynomial_isMonicOfDegree (by omega) (by omega) hSyl, fun i => ?_⟩
  have hmap : (integerRemainderNumerator U V k (2 * d)).map (Int.castRingHom ℚ) =
      C ((remainderCramerWordMatrix U V k
        (remainderCoefficientCount (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) k)
        (remainderCoefficientCount (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) k)
          (2 * d)).det : ℚ) *
        remainderMonicPolynomial (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) k :=
    integerRemainderNumerator_map U V k (2 * d) hcount hSyl
  have hden : ((remainderCramerWordMatrix U V k
        (remainderCoefficientCount (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) k)
        (remainderCoefficientCount (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) k)
          (2 * d)).det : ℚ) = ((integerRemainderFrame U V k (2 * d)).det : ℚ) :=
    (remainderCramerWordMatrix_denominator U V k (2 * d) hcount).trans
      (integerRemainderFrame_det U V k (2 * d) hcount).symm
  have h := congrArg (fun P => P.coeff i) hmap
  simp only [coeff_map, coeff_C_mul, eq_intCast] at h
  rw [hden] at h
  exact h

private theorem coeff_top {g : ℚ[X]} {j : ℕ} (hg : g.IsMonicOfDegree j) : g.coeff j = 1 := by
  have h := hg.monic.coeff_natDegree
  rwa [hg.natDegree_eq] at h

private theorem lower_part {g : ℚ[X]} {N : ℤ[X]} {D : ℤ} {j : ℕ} (hD : D ≠ 0)
    (hN : ∀ i, (N.coeff i : ℚ) = D * g.coeff i) (hg1 : g.coeff j = 1) :
    (if j = 0 then 0 else g.coeff (j - 1)) =
      ((if j = 0 then 0 else N.coeff (j - 1) : ℤ) : ℚ) / (N.coeff j : ℚ) := by
  have hD' : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  rw [hN j, hg1, mul_one]
  by_cases h0 : j = 0
  · simp [h0]
  · rw [ite_eq_right h0, ite_eq_right h0, hN (j - 1)]
    field_simp

private theorem upper_part {f : ℚ[X]} {N : ℤ[X]} {D : ℤ} {j : ℕ} (hD : D ≠ 0)
    (hN : ∀ i, (N.coeff i : ℚ) = D * f.coeff i) (hf1 : f.coeff (j + 1) = 1) :
    f.coeff j = (N.coeff j : ℚ) / (N.coeff (j + 1) : ℚ) := by
  have hD' : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  rw [hN j, hN (j + 1), hf1, mul_one]
  field_simp

/-- The quotient-root test and fraction are expressed by consecutive Cramer remainder rows. -/
theorem int_quotientRootAt (U V : ℤ[X]) {d j : ℕ} (hd : 1 ≤ d) (hU : U.natDegree = d)
    (hV : V.natDegree = d - 1) (hj : j + 1 ≤ d) :
    quotientRootAt (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) j =
      if (integerRemainderFrame U V j (2 * d)).det ≠ 0 ∧
          (j + 1 = d ∨ (integerRemainderFrame U V (j + 1) (2 * d)).det ≠ 0) then
        some (((if j = 0 then 0 else (integerRemainderNumerator U V j (2 * d)).coeff
          (j - 1) : ℤ) : ℚ) /
            ((integerRemainderNumerator U V j (2 * d)).coeff j : ℚ) -
          ((if j + 1 = d then U.coeff (d - 1) else
              (integerRemainderNumerator U V (j + 1) (2 * d)).coeff j : ℤ) : ℚ) /
            ((if j + 1 = d then U.coeff d else
              (integerRemainderNumerator U V (j + 1) (2 * d)).coeff (j + 1) : ℤ) : ℚ))
      else none := by
  have hu : (U.map (Int.castRingHom ℚ)).natDegree = d := by rw [map_natDegree, hU]
  have hU0 : U ≠ 0 := fun h => by rw [h, natDegree_zero] at hU; omega
  have hu0 : U.map (Int.castRingHom ℚ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hU0
  have hm0 := mask_lt U V hU hV (k := j) (by omega)
  have hm1 : sturmDegreeMask (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) (j + 1) =
      decide (j + 1 = d ∨ (integerRemainderFrame U V (j + 1) (2 * d)).det ≠ 0) := by
    by_cases h : j + 1 = d
    · rw [h, mask_top U V hU]
      simp
    · rw [mask_lt U V hU hV (by omega)]
      simp [h]
  unfold quotientRootAt
  rw [hm1, hm0]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases hc : (integerRemainderFrame U V j (2 * d)).det ≠ 0 ∧
      (j + 1 = d ∨ (integerRemainderFrame U V (j + 1) (2 * d)).det ≠ 0)
  · rw [ite_eq_left ⟨hc.2, hc.1⟩, ite_eq_left hc]
    obtain ⟨hdj, hor⟩ := hc
    obtain ⟨hgm, hgN⟩ := row_facts U V hU hV (k := j) (by omega) hdj
    have hrowj : quotientRow (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) j =
        remainderMonicPolynomial (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) j := by
      unfold quotientRow
      rw [ite_eq_right (by omega : j ≠ (U.map (Int.castRingHom ℚ)).natDegree)]
    have hlow := lower_part hdj hgN (coeff_top hgm)
    by_cases hjd : j + 1 = d
    · have hrow1 : quotientRow (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) (j + 1) =
          normalize (U.map (Int.castRingHom ℚ)) := by
        unfold quotientRow
        rw [ite_eq_left (by omega : j + 1 = (U.map (Int.castRingHom ℚ)).natDegree)]
      have hfm : (normalize (U.map (Int.castRingHom ℚ))).IsMonicOfDegree (j + 1) :=
        ⟨by rw [natDegree_normalize, hu]; omega, monic_normalize hu0⟩
      rw [hrow1, hrowj, monic_quotient_root hfm hgm, hlow, ite_eq_left hjd, ite_eq_left hjd]
      congr 1
      rw [normalize_apply, coe_normUnit_of_ne_zero hu0, coeff_mul_C, leadingCoeff, hu, coeff_map,
        coeff_map, eq_intCast, eq_intCast, show d - 1 = j by omega, div_eq_mul_inv ((U.coeff
          j : ℤ) : ℚ)]
    · have hdj1 : (integerRemainderFrame U V (j + 1) (2 * d)).det ≠ 0 := hor.resolve_left hjd
      obtain ⟨hfm, hfN⟩ := row_facts U V hU hV (k := j + 1) (by omega) hdj1
      have hrow1 : quotientRow (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ)) (j + 1) =
          remainderMonicPolynomial (U.map (Int.castRingHom ℚ)) (V.map (Int.castRingHom ℚ))
            (j + 1) := by
        unfold quotientRow
        rw [ite_eq_right (by omega : j + 1 ≠ (U.map (Int.castRingHom ℚ)).natDegree)]
      rw [hrow1, hrowj, monic_quotient_root hfm hgm, hlow, ite_eq_right hjd, ite_eq_right hjd,
        upper_part hdj1 hfN (coeff_top hfm)]
  · rw [ite_eq_right (fun h => hc ⟨h.2, h.1⟩), ite_eq_right hc]

/-- Nonzero determinant tests give nonzero leading coefficients in both denominator factors. -/
theorem int_quotient_denominators_ne_zero (U V : ℤ[X]) {d j : ℕ} (hd : 1 ≤ d) (hU : U.natDegree = d)
    (hV : V.natDegree = d - 1) (hj : j + 1 ≤ d)
    (h : (integerRemainderFrame U V j (2 * d)).det ≠ 0 ∧
      (j + 1 = d ∨ (integerRemainderFrame U V (j + 1) (2 * d)).det ≠ 0)) :
    (integerRemainderNumerator U V j (2 * d)).coeff j ≠ 0 ∧
      (if j + 1 = d then U.coeff d else (integerRemainderNumerator U V (j + 1) (2 * d)).coeff
        (j + 1)) ≠ 0 := by
  have hU0 : U ≠ 0 := fun h => by rw [h, natDegree_zero] at hU; omega
  have key : ∀ k, k < d → (integerRemainderFrame U V k (2 * d)).det ≠ 0 →
      (integerRemainderNumerator U V k (2 * d)).coeff k ≠ 0 := by
    intro k hk hdet
    obtain ⟨hm, hN⟩ := row_facts U V hU hV hk hdet
    have e := hN k
    rw [coeff_top hm, mul_one] at e
    exact Int.cast_ne_zero.mp (e ▸ Int.cast_ne_zero.mpr hdet)
  refine ⟨key j (by omega) h.1, ?_⟩
  by_cases hjd : j + 1 = d
  · rw [ite_eq_left hjd, ← hU]
    exact leadingCoeff_ne_zero.mpr hU0
  · rw [ite_eq_right hjd]
    exact key (j + 1) (by omega) (h.2.resolve_left hjd)

end RelativizedClasses
