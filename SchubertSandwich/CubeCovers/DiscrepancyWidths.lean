import SchubertSandwich.CubeCovers.DiscrepancyMembership
import SchubertSandwich.CubeCovers.DiscrepancyBounds
import Mathlib.Tactic.FieldSimp

/-! # Pivot widths for the three exact rational descriptors

The proofs use the existing inverse and slab coefficients. Rational row division gives the
exact width; only its common upper estimate uses a real square root.
-/

open Matrix
open scoped BigOperators

namespace CubeCovers.DiscrepancySlab

variable {d : ℕ}

/-- The real interval width is exactly the cast of its rational row-width quotient. -/
theorem pivot_width_realCast (S : DiscrepancySlab ℚ d) (f x : Fin d → ℝ)
    (horder : S.lower ≤ S.upper) :
    S.realCast.pivotUpper f x - S.realCast.pivotLower f x =
      (((S.upper - S.lower) / |S.row S.pivot| : ℚ) : ℝ) := by
  rw [pivot_width]
  · simp only [realCast, Rat.cast_div, Rat.cast_sub, Rat.cast_abs]
  · change (S.lower : ℝ) ≤ (S.upper : ℝ)
    exact_mod_cast horder

/-- A signed inverse row has the same absolute-coordinate maximizers as the unsigned row. -/
theorem signedInverseRow_firstAbsMax_iff (data : RationalAffineData d)
    (j pivot : Fin d) (negative : Bool) :
    IsFirstAbsMax (signedInverseRow data j negative) pivot ↔
      IsFirstAbsMax (data.linear⁻¹ j) pivot := by
  unfold signedInverseRow
  split_ifs
  · simp only [IsFirstAbsMax, Pi.neg_apply, abs_neg, rationalMatrixInverse_eq_inv]
  · simp only [rationalMatrixInverse_eq_inv]

/-- Negating an inverse row does not alter its absolute pivot size. -/
theorem abs_signedInverseRow (data : RationalAffineData d) (j pivot : Fin d)
    (negative : Bool) :
    |signedInverseRow data j negative pivot| = |data.linear⁻¹ j pivot| := by
  unfold signedInverseRow
  split_ifs
  · simp only [Pi.neg_apply, abs_neg, rationalMatrixInverse_eq_inv]
  · rw [rationalMatrixInverse_eq_inv]

/-- The narrow good-case interval has row width divided by a quantitatively nonzero pivot. -/
theorem goodSmall_pivot_width_le (data : RationalAffineData d)
    (hdet : data.linear.det ≠ 0) (h K ε : ℚ) (he0 : 0 ≤ ε)
    (hA : ∀ i, (∑ j, |data.linear i j|) ≤ K + 1)
    (j pivot : Fin d) (negative : Bool)
    (hp : IsFirstAbsMax (signedInverseRow data j negative) pivot)
    (f x : Fin d → ℝ) :
    (goodSmall data h K ε j negative pivot).realCast.pivotUpper f x -
      (goodSmall data h K ε j negative pivot).realCast.pivotLower f x ≤
        ((3 * data.inverseNorm * ε * d * (K + 1) : ℚ) : ℝ) := by
  have ha := data.inverseNorm_nonneg
  have hp0 := hp.ne_zero (signedInverseRow_ne_zero data hdet j negative)
  have hpPos : 0 < |signedInverseRow data j negative pivot| := abs_pos.mpr hp0
  have hmax := (signedInverseRow_firstAbsMax_iff data j pivot negative).mp hp
  have hprod := inverseRow_pivot_lower data.linear hdet (K + 1) hA j pivot hmax
  rw [← abs_signedInverseRow data j pivot negative] at hprod
  have hdiv : 3 * data.inverseNorm * ε / |signedInverseRow data j negative pivot| ≤
      3 * data.inverseNorm * ε * d * (K + 1) := by
    apply (div_le_iff₀ hpPos).2
    have hm := mul_le_mul_of_nonneg_left hprod
      (show 0 ≤ 3 * data.inverseNorm * ε by positivity)
    nlinarith
  have horder : (goodSmall data h K ε j negative pivot).lower ≤
      (goodSmall data h K ε j negative pivot).upper := by
    change goodCutoff data h ε ≤ goodOuterBound data h ε
    unfold goodCutoff goodOuterBound
    nlinarith [mul_nonneg ha he0]
  rw [pivot_width_realCast _ f x horder, goodSmall_row_width]
  change ((3 * data.inverseNorm * ε / |signedInverseRow data j negative pivot| : ℚ) : ℝ) ≤ _
  exact_mod_cast hdiv

/-- Every narrow good-case descriptor has the common discrepancy width. -/
theorem goodSmall_width_le (data : RationalAffineData d) (hdet : data.linear.det ≠ 0)
    (h K ε : ℚ) (hh : 0 ≤ h) (hK : 0 ≤ K) (he : ε = K * h ^ 2 / 4)
    (hA : ∀ i, (∑ j, |data.linear i j|) ≤ K + 1)
    (hsmall : data.inverseNorm ^ 2 * h ≤ 1) (j pivot : Fin d) (negative : Bool)
    (hp : IsFirstAbsMax (signedInverseRow data j negative) pivot)
    (f x : Fin d → ℝ) :
    (goodSmall data h K ε j negative pivot).realCast.pivotUpper f x -
      (goodSmall data h K ε j negative pivot).realCast.pivotLower f x ≤
        discrepancyWidthBound d (K : ℝ) (h : ℝ) := by
  have he0 : 0 ≤ ε := by rw [he]; positivity
  have ha := data.inverseNorm_nonneg
  calc
    _ ≤ ((3 * data.inverseNorm * ε * d * (K + 1) : ℚ) : ℝ) :=
      goodSmall_pivot_width_le data hdet h K ε he0 hA j pivot negative hp f x
    _ = 3 * (data.inverseNorm : ℝ) * ((K : ℝ) * (h : ℝ) ^ 2 / 4) * d * ((K : ℝ) + 1) := by
      rw [he]
      push_cast
      ring
    _ ≤ _ := discrepancy_small_width_le d (by exact_mod_cast ha) (by exact_mod_cast hK)
      (by exact_mod_cast hh) (by exact_mod_cast hsmall)

/-- The full maximal-inverse-row interval has width at most twice d times its inverse scale. -/
theorem goodLarge_pivot_width_le (data : RationalAffineData d)
    (hdet : data.linear.det ≠ 0) (h K ε : ℚ) (hh : 0 ≤ h) (he0 : 0 ≤ ε)
    (j pivot : Fin d)
    (hj : IsFirstAbsMax (fun j => ∑ k, |rationalMatrixInverse data.linear j k|) j)
    (hp : IsFirstAbsMax (rationalMatrixInverse data.linear j) pivot)
    (f x : Fin d → ℝ) :
    (goodLarge data h K ε j pivot).realCast.pivotUpper f x -
      (goodLarge data h K ε j pivot).realCast.pivotLower f x ≤
        ((2 * d * (h / 2 / data.inverseNorm + ε) : ℚ) : ℝ) := by
  have hrow : rationalMatrixInverse data.linear j ≠ 0 := by
    simpa only [rationalMatrixInverse_eq_inv] using inverseRow_ne_zero data.linear hdet j
  have hpPos := abs_pos.mpr (hp.ne_zero hrow)
  have ha : 0 < data.inverseNorm := by
    rw [inverseNorm_eq_of_firstAbsMax data hj]
    exact lt_of_lt_of_le hpPos
      (Finset.single_le_sum (fun k _ => abs_nonneg (rationalMatrixInverse data.linear j k))
        (Finset.mem_univ pivot))
  have hsum : data.inverseNorm ≤ d * |rationalMatrixInverse data.linear j pivot| := by
    rw [inverseNorm_eq_of_firstAbsMax data hj]
    exact rowSum_le_dim_mul_pivot _ pivot hp
  have hdiv : 2 * goodOuterBound data h ε / |rationalMatrixInverse data.linear j pivot| ≤
      2 * d * (h / 2 / data.inverseNorm + ε) := by
    apply (div_le_iff₀ hpPos).2
    have hcoef : 0 ≤ 2 * (h / 2 / data.inverseNorm + ε) := by positivity
    have hm := mul_le_mul_of_nonneg_left hsum hcoef
    calc
      2 * goodOuterBound data h ε =
          (2 * (h / 2 / data.inverseNorm + ε)) * data.inverseNorm := by
        unfold goodOuterBound
        field_simp
      _ ≤ (2 * (h / 2 / data.inverseNorm + ε)) *
          (d * |rationalMatrixInverse data.linear j pivot|) := hm
      _ = _ := by ring
  have houter0 : 0 ≤ goodOuterBound data h ε := by
    unfold goodOuterBound
    positivity
  have horder : (goodLarge data h K ε j pivot).lower ≤
      (goodLarge data h K ε j pivot).upper := by
    change -goodOuterBound data h ε ≤ goodOuterBound data h ε
    linarith
  rw [pivot_width_realCast _ f x horder, goodLarge_row_width]
  change ((2 * goodOuterBound data h ε / |rationalMatrixInverse data.linear j pivot| : ℚ) : ℝ) ≤ _
  exact_mod_cast hdiv

/-- Every full maximal-inverse-row descriptor has the common discrepancy width. -/
theorem goodLarge_width_le (data : RationalAffineData d) (hdet : data.linear.det ≠ 0)
    (h K ε : ℚ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 0 ≤ K)
    (he : ε = K * h ^ 2 / 4) (hlarge : 1 < data.inverseNorm ^ 2 * h)
    (j pivot : Fin d)
    (hj : IsFirstAbsMax (fun j => ∑ k, |rationalMatrixInverse data.linear j k|) j)
    (hp : IsFirstAbsMax (rationalMatrixInverse data.linear j) pivot)
    (f x : Fin d → ℝ) :
    (goodLarge data h K ε j pivot).realCast.pivotUpper f x -
      (goodLarge data h K ε j pivot).realCast.pivotLower f x ≤
        discrepancyWidthBound d (K : ℝ) (h : ℝ) := by
  have he0 : 0 ≤ ε := by rw [he]; positivity
  have ha0 := data.inverseNorm_nonneg
  have ha : 0 < data.inverseNorm := by nlinarith
  calc
    _ ≤ ((2 * d * (h / 2 / data.inverseNorm + ε) : ℚ) : ℝ) :=
      goodLarge_pivot_width_le data hdet h K ε hh he0 j pivot hj hp f x
    _ = 2 * d * ((h : ℝ) / 2 / (data.inverseNorm : ℝ) + (K : ℝ) * (h : ℝ) ^ 2 / 4) := by
      rw [he]
      push_cast
      ring
    _ ≤ _ := discrepancy_large_width_le d (by exact_mod_cast ha) (by exact_mod_cast hK)
      (by exact_mod_cast hh) (by exact_mod_cast hh1) (by exact_mod_cast hlarge)

/-- The bad-case tolerance retains its quadratic bound before pivot division. -/
theorem bad_tolerance_le (data : RationalAffineData d) (normal : Fin d → ℚ)
    (h K δ ε : ℚ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 0 ≤ K)
    (he : ε = K * h ^ 2 / 4) (hδ : δ ≤ K * h ^ 2 / 32)
    (hv : ∀ i, |normal i| ≤ 1)
    (hrow : (∑ i, |(normal ᵥ* data.linear) i|) ≤ 4 * d * (δ + K * h)) :
    badTolerance data.linear normal h ε ≤ 4 * d * K * h ^ 2 := by
  have hvsum : (∑ i, |normal i|) ≤ (d : ℚ) := by
    calc
      _ ≤ ∑ _ : Fin d, (1 : ℚ) := Finset.sum_le_sum fun i _ => hv i
      _ = _ := by simp
  have hτ := discrepancy_bad_tolerance_le d (K := (K : ℝ)) (h := (h : ℝ))
    (δ := (δ : ℝ)) (v := ((∑ i, |normal i| : ℚ) : ℝ))
    (s := ((∑ i, |(normal ᵥ* data.linear) i| : ℚ) : ℝ)) (by exact_mod_cast hK)
    (by exact_mod_cast hh) (by exact_mod_cast hh1) (by exact_mod_cast hδ)
    (by exact_mod_cast hvsum) (by exact_mod_cast hrow)
  have hτcast : (badTolerance data.linear normal h ε : ℝ) ≤
      4 * d * (K : ℝ) * (h : ℝ) ^ 2 := by
    simpa only [badTolerance, he, Rat.cast_add, Rat.cast_mul, Rat.cast_div,
      Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hτ
  exact_mod_cast hτcast

/-- Twice the bad-case tolerance is at most the quadratic slab width. -/
theorem bad_twice_tolerance_le (data : RationalAffineData d) (normal : Fin d → ℚ)
    (h K δ ε : ℚ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 0 ≤ K)
    (he : ε = K * h ^ 2 / 4) (hδ : δ ≤ K * h ^ 2 / 32)
    (hv : ∀ i, |normal i| ≤ 1)
    (hrow : (∑ i, |(normal ᵥ* data.linear) i|) ≤ 4 * d * (δ + K * h)) :
    2 * badTolerance data.linear normal h ε ≤ 8 * d * K * h ^ 2 := by
  have hτ := bad_tolerance_le data normal h K δ ε hh hh1 hK he hδ hv hrow
  nlinarith

/-- A unit pivot turns the symmetric bad-case row band into an interval of length twice τ. -/
theorem bad_pivot_width (data : RationalAffineData d) (normal : Fin d → ℚ)
    (h K ε : ℚ) (hh : 0 ≤ h) (he0 : 0 ≤ ε)
    (pivot : Fin d) (hp : |normal pivot| = 1) (f x : Fin d → ℝ) :
    (bad data normal h K ε pivot).realCast.pivotUpper f x -
      (bad data normal h K ε pivot).realCast.pivotLower f x =
        ((2 * badTolerance data.linear normal h ε : ℚ) : ℝ) := by
  have hτ0 : 0 ≤ badTolerance data.linear normal h ε := by
    unfold badTolerance
    exact add_nonneg
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg he0 (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have horder : (bad data normal h K ε pivot).lower ≤
      (bad data normal h K ε pivot).upper := by
    change -badTolerance data.linear normal h ε ≤ badTolerance data.linear normal h ε
    linarith
  rw [pivot_width_realCast _ f x horder]
  change (((badTolerance data.linear normal h ε - -badTolerance data.linear normal h ε) /
    |normal pivot| : ℚ) : ℝ) = _
  rw [hp, div_one]
  congr 1
  ring

/-- Every unit-normal bad-case descriptor has the common discrepancy width. -/
theorem bad_width_le (data : RationalAffineData d) (normal : Fin d → ℚ)
    (h K δ ε : ℚ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 0 ≤ K)
    (he : ε = K * h ^ 2 / 4) (hδ : δ ≤ K * h ^ 2 / 32)
    (hv : ∀ i, |normal i| ≤ 1)
    (hrow : (∑ i, |(normal ᵥ* data.linear) i|) ≤ 4 * d * (δ + K * h))
    (pivot : Fin d) (hp : |normal pivot| = 1) (f x : Fin d → ℝ) :
    (bad data normal h K ε pivot).realCast.pivotUpper f x -
      (bad data normal h K ε pivot).realCast.pivotLower f x ≤
        discrepancyWidthBound d (K : ℝ) (h : ℝ) := by
  have he0 : 0 ≤ ε := by rw [he]; positivity
  rw [bad_pivot_width data normal h K ε hh he0 pivot hp f x]
  have hw := bad_twice_tolerance_le data normal h K δ ε hh hh1 hK he hδ hv hrow
  exact (show ((2 * badTolerance data.linear normal h ε : ℚ) : ℝ) ≤
      8 * d * (K : ℝ) * (h : ℝ) ^ 2 by exact_mod_cast hw).trans
    (discrepancy_bad_width_le d (by exact_mod_cast hK)
      (by exact_mod_cast hh) (by exact_mod_cast hh1))

end CubeCovers.DiscrepancySlab
