import SchubertSandwich.CubeCovers.RationalAffine

/-! # Rational affine enclosure tests

Strict inner membership is a finite rational comparison after computing the
inverse row norm. Outer rational witnesses also give real enclosure members;
the reverse polyhedron-feasibility bridge belongs to the LP layer.
-/

namespace CubeCovers

open Matrix

/-- A nonnegative multiple of the maximum row sum is bounded exactly when every row is bounded. -/
theorem rationalRowSumMax_mul_le_iff {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b c : ℚ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    rationalRowSumMax A * b ≤ c ↔ ∀ i, (∑ j, |A i j|) * b ≤ c := by
  constructor
  · intro h i
    exact (mul_le_mul_of_nonneg_right (rowSum_le_rationalRowSumMax A i) hb).trans h
  · intro h
    rcases rationalRowSumMax_eq_zero_or_row A with hzero | ⟨i, hi⟩
    · simpa only [hzero, zero_mul] using hc
    · simpa only [hi] using h i

/-- A closed sup-norm comparison on rational coordinates is a finite rational test. -/
theorem norm_castVector_le_iff {d : ℕ} (x : Fin d → ℚ) (r : ℚ) :
    ‖(fun i => (x i : ℝ))‖ ≤ (r : ℝ) ↔ 0 ≤ r ∧ ∀ i, |x i| ≤ r := by
  constructor
  · intro h
    have hr : (0 : ℝ) ≤ (r : ℝ) := (norm_nonneg _).trans h
    refine ⟨Rat.cast_nonneg.mp hr, ?_⟩
    intro i
    have hi : ‖(x i : ℝ)‖ ≤ (r : ℝ) := (norm_le_pi_norm _ i).trans h
    have hcast : ((|x i| : ℚ) : ℝ) ≤ (r : ℝ) := by
      simpa only [Real.norm_eq_abs, Rat.cast_abs] using hi
    exact Rat.cast_le.mp hcast
  · rintro ⟨hr, hx⟩
    apply (pi_norm_le_iff_of_nonneg (Rat.cast_nonneg.mpr hr)).mpr
    intro i
    have hcast : ((|x i| : ℚ) : ℝ) ≤ (r : ℝ) := Rat.cast_le.mpr (hx i)
    simpa only [Real.norm_eq_abs, Rat.cast_abs] using hcast

/-- A strict sup-norm comparison includes a positive-margin guard, even in dimension zero. -/
theorem norm_castVector_lt_iff {d : ℕ} (x : Fin d → ℚ) (r : ℚ) :
    ‖(fun i => (x i : ℝ))‖ < (r : ℝ) ↔ 0 < r ∧ ∀ i, |x i| < r := by
  constructor
  · intro h
    have hr : (0 : ℝ) < (r : ℝ) := (norm_nonneg _).trans_lt h
    refine ⟨Rat.cast_pos.mp hr, ?_⟩
    intro i
    have hi : ‖(x i : ℝ)‖ < (r : ℝ) := (norm_le_pi_norm _ i).trans_lt h
    have hcast : ((|x i| : ℚ) : ℝ) < (r : ℝ) := by
      simpa only [Real.norm_eq_abs, Rat.cast_abs] using hi
    exact Rat.cast_lt.mp hcast
  · rintro ⟨hr, hx⟩
    have hpi (i : Fin d) : ‖(x i : ℝ)‖ < (r : ℝ) := by
      have hcast : ((|x i| : ℚ) : ℝ) < (r : ℝ) := Rat.cast_lt.mpr (hx i)
      simpa only [Real.norm_eq_abs, Rat.cast_abs] using hcast
    simpa using! (pi_norm_lt_iff (x := fun i : Fin d => (x i : ℝ))
      (Rat.cast_pos.mpr hr)).mpr hpi

namespace RationalAffineData

/-- The interior-core test as strict rational inverse-coordinate comparisons. -/
def RationalInner {d : ℕ} (data : RationalAffineData d) (r e : ℚ) (t : Fin d → ℚ) : Prop :=
  let margin := r - 2 * data.inverseNorm * e
  0 < margin ∧ ∀ i, |(rationalMatrixInverse data.linear *ᵥ (t - data.value)) i| < margin


/-- Conditioning is a finite family of rational inverse-row comparisons. -/
theorem rationalGood_iff_rows {d : ℕ} (data : RationalAffineData d)
    (δ K h : ℚ) (hbudget : 0 ≤ δ + K * h) :
    data.RationalGood δ K h ↔ data.linear.det ≠ 0 ∧
      ∀ i, (∑ j, |rationalMatrixInverse data.linear i j|) * (δ + K * h) ≤ 1 / 4 := by
  exact and_congr_right fun _ =>
    rationalRowSumMax_mul_le_iff _ _ _ hbudget (by norm_num)

/-- Strict inner membership uses coordinate and row-pair tests, including empty guards. -/
theorem rationalInner_iff_row_pairs {d : ℕ} (data : RationalAffineData d)
    (r e : ℚ) (he : 0 ≤ e) (t : Fin d → ℚ) :
    data.RationalInner r e t ↔
      0 < r ∧
      (∀ j, 2 * (∑ k, |rationalMatrixInverse data.linear j k|) * e < r) ∧
      (∀ i, |(rationalMatrixInverse data.linear *ᵥ (t - data.value)) i| < r) ∧
      ∀ i j, |(rationalMatrixInverse data.linear *ᵥ (t - data.value)) i| +
        2 * (∑ k, |rationalMatrixInverse data.linear j k|) * e < r := by
  have hnonneg : 0 ≤ 2 * data.inverseNorm * e :=
    mul_nonneg (mul_nonneg (by norm_num) data.inverseNorm_nonneg) he
  have hrow (j : Fin d) :
      2 * (∑ k, |rationalMatrixInverse data.linear j k|) * e ≤
        2 * data.inverseNorm * e :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (rowSum_le_rationalRowSumMax _ j) (by norm_num)) he
  constructor
  · rintro ⟨hmargin, hcoordinates⟩
    refine ⟨by linarith, (fun j => ?_), (fun i => ?_), (fun i j => ?_)⟩
    · linarith only [hmargin, hrow j]
    · linarith only [hcoordinates i, hnonneg]
    · linarith only [hcoordinates i, hrow j]
  · rintro ⟨hr, hrows, hcoordinates, hpairs⟩
    rcases rationalRowSumMax_eq_zero_or_row (rationalMatrixInverse data.linear) with
      hzero | ⟨j, hj⟩
    · have hn : data.inverseNorm = 0 := hzero
      simpa only [RationalInner, hn, mul_zero, zero_mul, sub_zero] using
        And.intro hr hcoordinates
    · have hn : data.inverseNorm = ∑ k, |rationalMatrixInverse data.linear j k| := hj
      change 0 < r - 2 * data.inverseNorm * e ∧ _
      rw [hn]
      exact ⟨by linarith only [hrows j], fun i => by linarith only [hpairs i j]⟩

/-- The rational strict test is exactly membership in the real affine interior core. -/
theorem mem_innerSet_cast_iff {d : ℕ} (data : RationalAffineData d)
    (hdet : data.linear.det ≠ 0) (r e : ℚ) (t : Fin d → ℚ) :
    (fun i => (t i : ℝ)) ∈ innerSet data.realValue (data.realEquiv hdet) (r : ℝ) (e : ℝ) ↔
      data.RationalInner r e t := by
  have ht : (fun i => (t i : ℝ)) - data.realValue =
      fun i => ((t - data.value) i : ℝ) := by
    ext i
    simp only [Pi.sub_apply, realValue, Rat.cast_sub]
  have hmargin : (r : ℝ) - 2 * (data.inverseNorm : ℝ) * (e : ℝ) =
      ((r - 2 * data.inverseNorm * e : ℚ) : ℝ) := by
    simp only [Rat.cast_sub, Rat.cast_mul, Rat.cast_ofNat]
  change ‖data.realInverse ((fun i => (t i : ℝ)) - data.realValue)‖ <
      (r : ℝ) - 2 * ‖data.realInverse‖ * (e : ℝ) ↔ _
  rw [ht, realInverse_cast, ← cast_inverseNorm, hmargin]
  exact norm_castVector_lt_iff _ _


end RationalAffineData

end CubeCovers
