import SchubertSandwich.CubeCovers.DiscrepancyRational
import SchubertSandwich.CubeCovers.DiscrepancyRows
import SchubertSandwich.CubeCovers.InverseBox

/-! # Discrepancies belong to one of the three row slabs

Failure of the strict inner norm supplies a signed inverse row. The other good case
uses a first maximal inverse row, and the bad case uses the prescribed normalized normal.
-/

open Matrix Metric Set
open scoped BigOperators

namespace CubeCovers.DiscrepancySlab

variable {d : ℕ}

/-- A signed rational inverse row acts as the corresponding signed real inverse coordinate. -/
theorem signedInverseRow_dot_real (data : RationalAffineData d) (j : Fin d)
    (negative : Bool) (x : Fin d → ℝ) :
    (fun i => (signedInverseRow data j negative i : ℝ)) ⬝ᵥ x =
      if negative then -data.realInverse x j else data.realInverse x j := by
  cases negative <;>
    simp only [signedInverseRow, Bool.false_eq_true, ite_false, ite_true, Pi.neg_apply,
      rationalMatrixInverse_eq_inv, Rat.cast_neg, dotProduct, neg_mul,
      Finset.sum_neg_distrib, RationalAffineData.realInverse_apply]

/-- A signed row of the inverse of a nonsingular matrix is nonzero. -/
theorem signedInverseRow_ne_zero (data : RationalAffineData d) (hdet : data.linear.det ≠ 0)
    (j : Fin d) (negative : Bool) : signedInverseRow data j negative ≠ 0 := by
  cases negative <;>
    simpa only [signedInverseRow, Bool.false_eq_true, ite_false, ite_true,
      rationalMatrixInverse_eq_inv, neg_ne_zero] using inverseRow_ne_zero data.linear hdet j

/-- The inverse-box radius is the exact rational closed-outer bound. -/
theorem inverseBox_bound (data : RationalAffineData d) (hdet : data.linear.det ≠ 0)
    (h ε : ℚ) {t : Fin d → ℝ}
    (ht : t ∈ inverseBox data.realValue (data.realEquiv hdet) ((h : ℝ) / 2) (ε : ℝ)) :
    ‖data.realInverse (t - data.realValue)‖ ≤ (goodOuterBound data h ε : ℝ) := by
  change ‖(data.realEquiv hdet).symm.toContinuousLinearMap (t - data.realValue)‖ ≤
    (h : ℝ) / 2 + ‖(data.realEquiv hdet).symm.toContinuousLinearMap‖ * (ε : ℝ) at ht
  rw [data.realEquiv_symm_toContinuousLinearMap, ← data.cast_inverseNorm] at ht
  simpa only [goodOuterBound, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using ht

/-- Failure of strict-inner membership is the non-strict inverse-norm lower bound. -/
theorem not_innerSet_bound (data : RationalAffineData d) (hdet : data.linear.det ≠ 0)
    (h ε : ℚ) {t : Fin d → ℝ}
    (ht : t ∉ innerSet data.realValue (data.realEquiv hdet) ((h : ℝ) / 2) (ε : ℝ)) :
    (goodCutoff data h ε : ℝ) ≤ ‖data.realInverse (t - data.realValue)‖ := by
  apply le_of_not_gt
  intro hlt
  apply ht
  change ‖(data.realEquiv hdet).symm.toContinuousLinearMap (t - data.realValue)‖ <
    (h : ℝ) / 2 - 2 * ‖(data.realEquiv hdet).symm.toContinuousLinearMap‖ * (ε : ℝ)
  rw [data.realEquiv_symm_toContinuousLinearMap, ← data.cast_inverseNorm]
  simpa only [goodCutoff, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_ofNat] using hlt

/-- A discrepancy outside the strict core has a signed-row selector and a deterministic pivot. -/
theorem exists_goodSmall_selector (hd : 0 < d) (data : RationalAffineData d)
    (hdet : data.linear.det ≠ 0) (h K ε : ℚ) {t : Fin d → ℝ}
    (hbox : ∀ i, |t i - data.realValue i| ≤ ((K + 1) * h : ℚ))
    (houter : t ∈ inverseBox data.realValue (data.realEquiv hdet) ((h : ℝ) / 2) (ε : ℝ))
    (hinner : t ∉ innerSet data.realValue (data.realEquiv hdet) ((h : ℝ) / 2) (ε : ℝ)) :
    ∃ (j : Fin d) (negative : Bool) (pivot : Fin d),
      IsFirstAbsMax (signedInverseRow data j negative) pivot ∧
      signedInverseRow data j negative pivot ≠ 0 ∧
      t ∈ (goodSmall data h K ε j negative pivot).realCast.region data.realValue := by
  let x := data.realInverse (t - data.realValue)
  obtain ⟨j, hj, _⟩ := exists_unique_firstAbsMax hd x
  have hnorm : ‖x‖ = |x j| := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
      intro i
      simpa only [Real.norm_eq_abs] using hj.1 i
    · simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
  obtain ⟨negative, hsign⟩ : ∃ negative : Bool,
      (if negative then -x j else x j) = |x j| := by
    by_cases hx : x j < 0
    · exact ⟨true, by simp only [ite_true, abs_of_neg hx]⟩
    · exact ⟨false, by simp only [Bool.false_eq_true, ite_false, abs_of_nonneg (le_of_not_gt hx)]⟩
  obtain ⟨pivot, hp, _⟩ := exists_unique_firstAbsMax hd (signedInverseRow data j negative)
  refine ⟨j, negative, pivot, hp, hp.ne_zero (signedInverseRow_ne_zero data hdet j negative), ?_⟩
  have hlow := not_innerSet_bound data hdet h ε hinner
  have hupp := inverseBox_bound data hdet h ε houter
  have hval : (fun i => (signedInverseRow data j negative i : ℝ)) ⬝ᵥ
      (t - data.realValue) = ‖x‖ := by
    rw [signedInverseRow_dot_real]
    exact hsign.trans hnorm.symm
  change (∀ i, |t i - data.realValue i| ≤ ((K + 1) * h : ℚ)) ∧
    (goodCutoff data h ε : ℝ) ≤ _ ∧ _ ≤ (goodOuterBound data h ε : ℝ)
  exact ⟨hbox, hval.symm ▸ hlow, hval.symm ▸ hupp⟩

/-- A first maximal inverse row, with its first maximal pivot, covers the entire good outer box. -/
theorem exists_goodLarge_selector (hd : 0 < d) (data : RationalAffineData d)
    (hdet : data.linear.det ≠ 0) (h K ε : ℚ) {t : Fin d → ℝ}
    (hbox : ∀ i, |t i - data.realValue i| ≤ ((K + 1) * h : ℚ))
    (houter : t ∈ inverseBox data.realValue (data.realEquiv hdet) ((h : ℝ) / 2) (ε : ℝ)) :
    ∃ (j pivot : Fin d),
      IsFirstAbsMax (fun j => ∑ k, |rationalMatrixInverse data.linear j k|) j ∧
      IsFirstAbsMax (rationalMatrixInverse data.linear j) pivot ∧
      rationalMatrixInverse data.linear j pivot ≠ 0 ∧
      t ∈ (goodLarge data h K ε j pivot).realCast.region data.realValue := by
  obtain ⟨j, hj, _⟩ := exists_unique_firstAbsMax hd
    (fun j => ∑ k, |rationalMatrixInverse data.linear j k|)
  obtain ⟨pivot, hp, _⟩ := exists_unique_firstAbsMax hd (rationalMatrixInverse data.linear j)
  have hrow : rationalMatrixInverse data.linear j ≠ 0 := by
    simpa only [rationalMatrixInverse_eq_inv] using inverseRow_ne_zero data.linear hdet j
  refine ⟨j, pivot, hj, hp, hp.ne_zero hrow, ?_⟩
  have hupp := inverseBox_bound data hdet h ε houter
  have hcoordNorm : |data.realInverse (t - data.realValue) j| ≤
      ‖data.realInverse (t - data.realValue)‖ := by
    simpa only [Real.norm_eq_abs] using
      norm_le_pi_norm (data.realInverse (t - data.realValue)) j
  have hcoordinate := hcoordNorm.trans hupp
  change (∀ i, |t i - data.realValue i| ≤ ((K + 1) * h : ℚ)) ∧
    ((-(goodOuterBound data h ε) : ℚ) : ℝ) ≤
      (fun i => (rationalMatrixInverse data.linear j i : ℝ)) ⬝ᵥ (t - data.realValue) ∧
      (fun i => (rationalMatrixInverse data.linear j i : ℝ)) ⬝ᵥ (t - data.realValue) ≤
        (goodOuterBound data h ε : ℝ)
  rw [Rat.cast_neg]
  simpa only [rationalMatrixInverse_eq_inv, dotProduct, RationalAffineData.realInverse_apply]
    using And.intro hbox (abs_le.mp hcoordinate)

/-- A unit-sup-normal row has a unique first maximal pivot of absolute value one. -/
theorem exists_bad_pivot (hd : 0 < d) (normal : Fin d → ℚ)
    (hbound : ∀ i, |normal i| ≤ 1) (hunit : ∃ i, |normal i| = 1) :
    ∃ pivot, IsFirstAbsMax normal pivot ∧ |normal pivot| = 1 := by
  obtain ⟨pivot, hp, _⟩ := exists_unique_firstAbsMax hd normal
  obtain ⟨i, hi⟩ := hunit
  exact ⟨pivot, hp, le_antisymm (hbound pivot) (hi ▸ hp.1 i)⟩

/-- The bad slab inequality places its target in the rational descriptor's real region. -/
theorem bad_mem_region (data : RationalAffineData d) (normal : Fin d → ℚ)
    (h K ε : ℚ) (pivot : Fin d) {t : Fin d → ℝ}
    (hbox : ∀ i, |t i - data.realValue i| ≤ ((K + 1) * h : ℚ))
    (hslab : |(fun i => (normal i : ℝ)) ⬝ᵥ (t - data.realValue)| ≤
      (badTolerance data.linear normal h ε : ℝ)) :
    t ∈ (bad data normal h K ε pivot).realCast.region data.realValue := by
  change (∀ i, |t i - data.realValue i| ≤ ((K + 1) * h : ℚ)) ∧
    ((-badTolerance data.linear normal h ε : ℚ) : ℝ) ≤
      (fun i => (normal i : ℝ)) ⬝ᵥ (t - data.realValue) ∧
      (fun i => (normal i : ℝ)) ⬝ᵥ (t - data.realValue) ≤
        (badTolerance data.linear normal h ε : ℝ)
  rw [Rat.cast_neg]
  exact ⟨hbox, abs_le.mp hslab⟩

end CubeCovers.DiscrepancySlab
