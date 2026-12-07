import SchubertSandwich.Paper.IntegerOuterGeometry
import SchubertSandwich.Paper.IntegerSlabGeometry
import SchubertSandwich.LinearProgramming.Matrix.InverseInnerFP

/-! # Exact membership at a rational target

A common positive target denominator is multiplied into the coefficient
denominator. This uses one integer representation for the affine value,
linear matrix, target, radius and error. The existing strict, closed and
slab comparisons then apply with that denominator.
-/

namespace Sandwich

open CubeCovers LinearProgramming Matrix

/-- Interpret a vector of signed numerators at one common denominator. -/
def rationalTargetPoint {d : ℕ} (numerator : ℕ → ℤ) (denominator : ℤ) : Fin d → ℚ :=
  fun i => (numerator i.val : ℚ) / (denominator : ℚ)

/-- The cleared target-minus-value numerator at the product of the two denominators. -/
def rationalTargetResidual (D P : ℤ) (T V : ℕ → ℤ) (i : ℕ) : ℤ :=
  D * T i - P * V i

private theorem rescale_rat_fraction (P D a : ℤ) (hP : P ≠ 0) (hD : D ≠ 0) :
    (((P * a : ℤ) : ℚ) / ((P * D : ℤ) : ℚ)) = (a : ℚ) / (D : ℚ) := by
  push_cast
  field_simp

private theorem rescale_real_fraction (P D a : ℤ) (hP : P ≠ 0) (hD : D ≠ 0) :
    (((P * a : ℤ) : ℝ) / ((P * D : ℤ) : ℝ)) = (a : ℝ) / (D : ℝ) := by
  push_cast
  field_simp

/-- Closed inverse-coordinate membership with arbitrary rational target coordinates. -/
theorem mem_inverseBox_rationalTarget_iff {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (V T : ℕ → ℤ) (D P R E : ℤ)
    (hD : 0 < D) (hP : 0 < P) (hR : 0 ≤ R) (hE : 0 ≤ E)
    (hB : ∀ i j : Fin d, data.linear i j = (B i j : ℚ) / D)
    (hV : ∀ i : Fin d, data.value i = (V i : ℚ) / D)
    (hdet : data.linear.det ≠ 0) :
    (fun i => (rationalTargetPoint (d := d) T P i : ℝ)) ∈
      inverseBox data.realValue (data.realEquiv hdet) (↑((R : ℚ) / D)) (↑((E : ℚ) / D)) ↔
    inverseOuterTest (fun i j => P * B i j) d (P * D) (P * R) (P * E)
      (rationalTargetResidual D P T V) := by
  have hB' (i j : Fin d) :
      data.linear i j = ((P * B i j : ℤ) : ℚ) / ((P * D : ℤ) : ℚ) := by
    rw [hB, rescale_rat_fraction _ _ _ hP.ne' hD.ne']
  have hV' (i : Fin d) :
      data.value i = ((P * V i : ℤ) : ℚ) / ((P * D : ℤ) : ℚ) := by
    rw [hV, rescale_rat_fraction _ _ _ hP.ne' hD.ne']
  have hT (i : Fin d) :
      ((D * T i : ℤ) : ℚ) / ((P * D : ℤ) : ℚ) = rationalTargetPoint T P i := by
    rw [mul_comm P D, rescale_rat_fraction _ _ _ hD.ne' hP.ne']
    rfl
  have hr := rescale_rat_fraction P D R hP.ne' hD.ne'
  have he := rescale_rat_fraction P D E hP.ne' hD.ne'
  unfold rationalTargetResidual
  simpa only [hT, hr, he] using
    (mem_inverseBox_iff_integer data (fun i j => P * B i j) (P * D) (mul_pos hP hD)
      hB' hdet (fun i => P * V i) (fun i => D * T i) hV'
      (P * R) (P * E) (mul_nonneg hP.le hR) (mul_nonneg hP.le hE))

/-- Strict inverse-coordinate membership with arbitrary rational target coordinates. -/
theorem mem_innerSet_rationalTarget_iff {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (V T : ℕ → ℤ) (D P R E : ℤ)
    (hD : 0 < D) (hP : 0 < P) (hE : 0 ≤ E)
    (hB : ∀ i j : Fin d, data.linear i j = (B i j : ℚ) / D)
    (hV : ∀ i : Fin d, data.value i = (V i : ℚ) / D)
    (hdet : data.linear.det ≠ 0) :
    (fun i => (rationalTargetPoint (d := d) T P i : ℝ)) ∈
      innerSet data.realValue (data.realEquiv hdet) (↑((R : ℚ) / D)) (↑((E : ℚ) / D)) ↔
    inverseInnerTest (fun i j => P * B i j) d (P * D) (P * R) (P * E)
      (rationalTargetResidual D P T V) := by
  let A := fun i j => P * B i j
  let Z := fun i => D * T i
  let U := fun i => P * V i
  have hDP : 0 < P * D := mul_pos hP hD
  have hB' (i j : Fin d) : data.linear i j = (A i j : ℚ) / ((P * D : ℤ) : ℚ) := by
    rw [hB]
    exact (rescale_rat_fraction P D (B i j) hP.ne' hD.ne').symm
  have hV' (i : Fin d) : data.value i = (U i : ℚ) / ((P * D : ℤ) : ℚ) := by
    rw [hV]
    exact (rescale_rat_fraction P D (V i) hP.ne' hD.ne').symm
  have hA : (Matrix.of fun i j : Fin d => A i j).det ≠ 0 :=
    (rationalAffine_det_iff data A (P * D) hDP.ne' hB').mp hdet
  have hT (i : Fin d) : (Z i : ℚ) / ((P * D : ℤ) : ℚ) = rationalTargetPoint T P i := by
    change ((D * T i : ℤ) : ℚ) / ((P * D : ℤ) : ℚ) = _
    rw [mul_comm P D, rescale_rat_fraction _ _ _ hD.ne' hP.ne']
    rfl
  have hinner := data.mem_innerSet_cast_iff hdet
    (((P * R : ℤ) : ℚ) / ((P * D : ℤ) : ℚ))
    (((P * E : ℤ) : ℚ) / ((P * D : ℤ) : ℚ))
    (fun i : Fin d => (Z i : ℚ) / ((P * D : ℤ) : ℚ))
  have hrows := rationalInner_iff_integer_rows data A (P * D) hDP hB' hA U Z hV'
    (P * R) (P * E) (mul_nonneg hP.le hE)
  have htest : data.RationalInner (((P * R : ℤ) : ℚ) / ((P * D : ℤ) : ℚ))
      (((P * E : ℤ) : ℚ) / ((P * D : ℤ) : ℚ))
      (fun i : Fin d => (Z i : ℚ) / ((P * D : ℤ) : ℚ)) ↔
      inverseInnerTest A d (P * D) (P * R) (P * E) (fun i => Z i - U i) := by
    simpa only [inverseInnerTest, Nat.forall_lt_iff_fin,
      safeInverseRowSum_of_regular A d (P * D) _ hA,
      safeInverseMulVecNum_of_regular A d (P * D) (fun i => Z i - U i) _ hA,
      safeInverseDen_of_regular A d hA] using hrows
  unfold rationalTargetResidual
  simpa only [hT, rescale_rat_fraction _ _ _ hP.ne' hD.ne', A, Z, U]
    using hinner.trans htest

/-- Membership in the computed-normal enclosure at any rational target. -/
theorem mem_slabBox_rationalTarget_iff {d : ℕ} (B : ℕ → ℕ → ℤ) (L V T : ℕ → ℤ)
    (D P N K R E : ℤ) (hD : 0 < D) (hP : 0 < P) (hN : 0 < N)
    (hK : 0 ≤ K) (hR : 0 ≤ R) (hE : 0 ≤ E) :
    let f : Fin d → ℝ := fun i => (V i : ℝ) / D
    let t : Fin d → ℝ := fun i => (rationalTargetPoint T P i : ℝ)
    let normal : Fin d → ℝ := fun i => (L i : ℝ) / N
    let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (B i j : ℝ) / D
    let r : ℝ := (R : ℝ) / D
    let ε : ℝ := (E : ℝ) / D
    t ∈ slabBox f normal ((K : ℝ) * r + ε) (r * rowOneNorm (normal ᵥ* A) + ε * rowOneNorm normal) ↔
      slabBoxTest d (P * D) K (P * R) (P * E) (fun i j => P * B i j) L
        (rationalTargetResidual D P T V) := by
  have hT (i : Fin d) :
      ((D * T i : ℤ) : ℝ) / ((P * D : ℤ) : ℝ) = (rationalTargetPoint (d := d) T P i : ℝ) := by
    rw [rationalTargetPoint, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast, mul_comm P D,
      rescale_real_fraction _ _ _ hD.ne' hP.ne']
  unfold rationalTargetResidual
  simpa only [hT, rescale_real_fraction _ _ _ hP.ne' hD.ne'] using
    (@mem_slabBox_iff_integer d (fun i j => P * B i j) L (fun i => P * V i) (fun i => D * T i)
      (P * D) N K (P * R) (P * E) (mul_pos hP hD) hN hK
      (mul_nonneg hP.le hR) (mul_nonneg hP.le hE))

end Sandwich
