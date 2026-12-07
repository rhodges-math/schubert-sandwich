import SchubertSandwich.CubeCovers.DiscrepancyWidths

/-! # Covering good and bad discrepancies

The existing inverse box and strict inner core give the two inverse-row cases. The existing
bad box-slab supplies the third case. Their ambient radius is uniformly `(K+1)h`.
-/

open Matrix Metric Set
open scoped BigOperators

namespace CubeCovers.DiscrepancySlab

variable {d : ℕ}

/-- Full-side conditioning places every good outer target in the common ambient box. -/
theorem good_outer_ambient (data : RationalAffineData d) (hdet : data.linear.det ≠ 0)
    (h K δ ε : ℚ) (hh : 0 ≤ h) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (he : ε = K * h ^ 2 / 4) (hcondition : data.inverseNorm * (δ + K * h) ≤ 1 / 4)
    (hA : rationalRowSumMax data.linear ≤ K + 1) {t : Fin d → ℝ}
    (ht : t ∈ inverseBox data.realValue (data.realEquiv hdet) ((h : ℝ) / 2) (ε : ℝ)) :
    ∀ i, |t i - data.realValue i| ≤ ((K + 1) * h : ℚ) := by
  have he0 : 0 ≤ ε := by rw [he]; positivity
  have ha := data.inverseNorm_nonneg
  have hconditionR : (data.inverseNorm : ℝ) * ((δ : ℝ) + (K : ℝ) * (h : ℝ)) ≤ 1 / 4 := by
    have hc : ((data.inverseNorm * (δ + K * h) : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ) :=
      Rat.cast_le.mpr hcondition
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hc
  have haε : (data.inverseNorm : ℝ) * (ε : ℝ) ≤ (h : ℝ) / 16 := by
    rw [he]
    push_cast
    exact discrepancy_inverse_error_le (a := (data.inverseNorm : ℝ)) (δ := (δ : ℝ))
      (K := (K : ℝ)) (h := (h : ℝ)) (by exact_mod_cast ha) (by exact_mod_cast hδ)
      (by exact_mod_cast hh) hconditionR
  have hhR : (0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hrad : (h : ℝ) / 2 + (data.inverseNorm : ℝ) * (ε : ℝ) ≤ (h : ℝ) := by linarith
  have hrad0 : 0 ≤ (h : ℝ) / 2 + (data.inverseNorm : ℝ) * (ε : ℝ) := by
    exact add_nonneg (by exact_mod_cast (div_nonneg hh (by norm_num : (0 : ℚ) ≤ 2)))
      (mul_nonneg (by exact_mod_cast ha) (by exact_mod_cast he0))
  have hAop : ‖data.realLinear‖ ≤ ((K + 1 : ℚ) : ℝ) := by
    change ‖(Matrix.mulVecLin (data.linear.map (algebraMap ℚ ℝ))).toContinuousLinearMap‖ ≤ _
    rw [← cast_rationalRowSumMax]
    exact_mod_cast hA
  have hnorm := norm_sub_le_of_mem_inverseBox ht
  rw [data.realEquiv_toContinuousLinearMap,
    data.realEquiv_symm_toContinuousLinearMap, ← data.cast_inverseNorm] at hnorm
  have hbox : ‖t - data.realValue‖ ≤ (((K + 1) * h : ℚ) : ℝ) := by
    calc
      _ ≤ ‖data.realLinear‖ * ((h : ℝ) / 2 + (data.inverseNorm : ℝ) * (ε : ℝ)) := hnorm
      _ ≤ ((K + 1 : ℚ) : ℝ) * ((h : ℝ) / 2 + (data.inverseNorm : ℝ) * (ε : ℝ)) :=
        mul_le_mul_of_nonneg_right hAop hrad0
      _ ≤ ((K + 1 : ℚ) : ℝ) * (h : ℝ) :=
        mul_le_mul_of_nonneg_left hrad (by exact_mod_cast (by linarith : (0 : ℚ) ≤ K + 1))
      _ = _ := by push_cast; rfl
  intro i
  have hcoord : |t i - data.realValue i| ≤ ‖t - data.realValue‖ := by
    simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (t - data.realValue) i
  exact hcoord.trans hbox

/-- The bad outer coordinate radius also fits inside the common ambient radius. -/
theorem bad_outer_radius_le (h K ε : ℚ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 0 ≤ K)
    (he : ε = K * h ^ 2 / 4) : (K + 1) * (h / 2) + ε ≤ (K + 1) * h := by
  have hh2 : h ^ 2 ≤ h := by nlinarith
  rw [he]
  have hm := mul_le_mul_of_nonneg_left hh2 hK
  nlinarith

/-- The two good cases cover every target in the outer box outside the strict core. -/
theorem exists_good_discrepancy_slab (hd : 0 < d) (data : RationalAffineData d)
    (hdet : data.linear.det ≠ 0) (h K δ ε : ℚ)
    (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (he : ε = K * h ^ 2 / 4) (hcondition : data.inverseNorm * (δ + K * h) ≤ 1 / 4)
    (hA : rationalRowSumMax data.linear ≤ K + 1) {t : Fin d → ℝ}
    (houter : t ∈ inverseBox data.realValue (data.realEquiv hdet) ((h : ℝ) / 2) (ε : ℝ))
    (hinner : t ∉ innerSet data.realValue (data.realEquiv hdet) ((h : ℝ) / 2) (ε : ℝ)) :
    ∃ (j : Fin d) (negative : Bool) (pivot : Fin d),
      let S := if data.inverseNorm ^ 2 * h ≤ 1 then goodSmall data h K ε j negative pivot
        else goodLarge data h K ε j pivot
      IsFirstAbsMax S.row pivot ∧ S.row pivot ≠ 0 ∧ S.lower ≤ S.upper ∧
      (¬data.inverseNorm ^ 2 * h ≤ 1 →
        IsFirstAbsMax (fun j => ∑ k, |rationalMatrixInverse data.linear j k|) j) ∧
      t ∈ S.realCast.region data.realValue ∧
      S.realCast.pivotUpper data.realValue t - S.realCast.pivotLower data.realValue t ≤
        discrepancyWidthBound d (K : ℝ) (h : ℝ) := by
  have hbox := good_outer_ambient data hdet h K δ ε hh hK hδ he hcondition hA houter
  have he0 : 0 ≤ ε := by rw [he]; positivity
  have ha0 := data.inverseNorm_nonneg
  by_cases hsmall : data.inverseNorm ^ 2 * h ≤ 1
  · obtain ⟨j, negative, pivot, hp, hnz, hmem⟩ :=
      exists_goodSmall_selector hd data hdet h K ε hbox houter hinner
    refine ⟨j, negative, pivot, ?_⟩
    dsimp only
    rw [ite_eq_left hsmall]
    refine ⟨hp, hnz, ?_, fun h => False.elim (h hsmall), hmem, ?_⟩
    · change goodCutoff data h ε ≤ goodOuterBound data h ε
      unfold goodCutoff goodOuterBound
      nlinarith [mul_nonneg ha0 he0]
    · exact goodSmall_width_le data hdet h K ε hh hK he
        (fun i => (rowSum_le_rationalRowSumMax data.linear i).trans hA)
        hsmall j pivot negative hp data.realValue t
  · obtain ⟨j, pivot, hj, hp, hnz, hmem⟩ :=
      exists_goodLarge_selector hd data hdet h K ε hbox houter
    refine ⟨j, false, pivot, ?_⟩
    dsimp only
    rw [ite_eq_right hsmall]
    refine ⟨hp, hnz, ?_, fun _ => hj, hmem, ?_⟩
    · change -goodOuterBound data h ε ≤ goodOuterBound data h ε
      have hout0 : 0 ≤ goodOuterBound data h ε := by unfold goodOuterBound; positivity
      linarith
    · exact goodLarge_width_le data hdet h K ε hh hh1 hK he
        (lt_of_not_ge hsmall) j pivot hj hp data.realValue t

/-- The bad outer box-slab has a unit deterministic pivot and the same width bound. -/
theorem exists_bad_discrepancy_slab (hd : 0 < d) (data : RationalAffineData d)
    (normal : Fin d → ℚ) (h K δ ε : ℚ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 0 ≤ K)
    (he : ε = K * h ^ 2 / 4) (hδ : δ ≤ K * h ^ 2 / 32)
    (hv : ∀ i, |normal i| ≤ 1) (hunit : ∃ i, |normal i| = 1)
    (hrow : (∑ i, |(normal ᵥ* data.linear) i|) ≤ 4 * d * (δ + K * h))
    {t : Fin d → ℝ}
    (ht : t ∈ slabBox data.realValue (fun i => (normal i : ℝ))
      (((K + 1) * (h / 2) + ε : ℚ) : ℝ) (badTolerance data.linear normal h ε : ℝ)) :
    ∃ pivot, IsFirstAbsMax normal pivot ∧ |normal pivot| = 1 ∧
      (bad data normal h K ε pivot).lower ≤ (bad data normal h K ε pivot).upper ∧
      t ∈ (bad data normal h K ε pivot).realCast.region data.realValue ∧
      (bad data normal h K ε pivot).realCast.pivotUpper data.realValue t -
        (bad data normal h K ε pivot).realCast.pivotLower data.realValue t ≤
          discrepancyWidthBound d (K : ℝ) (h : ℝ) := by
  obtain ⟨pivot, hp, hp1⟩ := exists_bad_pivot hd normal hv hunit
  have hradius := bad_outer_radius_le h K ε hh hh1 hK he
  have hnorm : ‖t - data.realValue‖ ≤ (((K + 1) * h : ℚ) : ℝ) :=
    ht.1.trans (by exact_mod_cast hradius)
  have hbox : ∀ i, |t i - data.realValue i| ≤ ((K + 1) * h : ℚ) := by
    intro i
    have hcoord : |t i - data.realValue i| ≤ ‖t - data.realValue‖ := by
      simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (t - data.realValue) i
    exact hcoord.trans hnorm
  have hε0 : 0 ≤ ε := by rw [he]; positivity
  have hτ0 : 0 ≤ badTolerance data.linear normal h ε := by
    unfold badTolerance
    exact add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg hε0 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  refine ⟨pivot, hp, hp1, ?_, bad_mem_region data normal h K ε pivot hbox ht.2, ?_⟩
  · change -badTolerance data.linear normal h ε ≤ badTolerance data.linear normal h ε
    linarith
  · exact bad_width_le data normal h K δ ε hh hh1 hK he hδ hv hrow pivot hp1 data.realValue t

end CubeCovers.DiscrepancySlab
