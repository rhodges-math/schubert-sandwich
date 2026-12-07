
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Contours.ArgumentModPi
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourSegments
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The argument increment along a root-free segment -/

namespace PolynomialSystems

open Complex Polynomial Set Finset
open scoped Polynomial BigOperators

private noncomputable def squareNormalized : ℂ →* ℂ where
  toFun z := (z / (‖z‖ : ℂ)) ^ 2
  map_one' := by simp
  map_mul' z w := by rw [norm_mul, ofReal_mul, ← div_mul_div_comm, mul_pow]

/-- Measure the total angle along the segment in terms of the changes of all linear factors. -/
noncomputable def segmentArgumentLift {ι : Type*} [Fintype ι] (q : ℂ[X]) (roots : ι → ℂ)
    (a b : ℂ) (t : ℝ) : ℝ :=
  (q.eval a).arg + ∑ i, ((contourPoint a b t - roots i) / (a - roots i)).arg

/-- The factorwise argument lift is continuous along a segment avoiding every listed root. -/
theorem continuousOn_segmentArgumentLift {ι : Type*} [Fintype ι] (q : ℂ[X]) (roots : ι → ℂ)
    (a b : ℂ) (havoid : ∀ i, ContourAvoids a b (roots i)) :
    ContinuousOn (segmentArgumentLift q roots a b) (Set.Icc 0 1) := by
  unfold segmentArgumentLift
  apply continuousOn_const.add
  apply continuousOn_finsetSum
  intro i _ t ht
  have hslit := contourPoint_ratio_mem_slitPlane (havoid i) ht
  have halong : ContinuousAt (fun s : ℝ => (contourPoint a b s - roots i) / (a - roots i)) t :=
    (((continuous_contourPoint a b).continuousAt).sub continuousAt_const).div_const _
  exact (ContinuousAt.comp' (f := fun s : ℝ => (contourPoint a b s - roots i) / (a - roots i))
    (continuousAt_arg hslit) halong).continuousWithinAt

/-- A polynomial with the given nonzero scalar and linear factors has zeros only at the listed
roots. -/
theorem polynomial_eval_ne_zero_of_factors {ι : Type*} [Fintype ι] {q : ℂ[X]} (roots : ι → ℂ)
    (lead : ℂ) (hfac : q = C lead * ∏ i, (X - C (roots i))) (hlead : lead ≠ 0)
    {z : ℂ} (hz : ∀ i, z ≠ roots i) : q.eval z ≠ 0 := by
  rw [hfac]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  exact mul_ne_zero hlead (Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i))

private theorem eval_along_segment_eq_product {ι : Type*} [Fintype ι] {q : ℂ[X]} (roots : ι → ℂ)
    (lead : ℂ) (hfac : q = C lead * ∏ i, (X - C (roots i))) (a b : ℂ)
    (havoid : ∀ i, ContourAvoids a b (roots i)) (t : ℝ) :
    q.eval a * (∏ i, (contourPoint a b t - roots i) / (a - roots i)) =
      q.eval (contourPoint a b t) := by
  rw [hfac]
  simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_X, Finset.prod_div_distrib]
  let A := ∏ i : ι, (a - roots i)
  let B := ∏ i : ι, (contourPoint a b t - roots i)
  have hprod : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (havoid i).left_ne
  change (lead * A) * (B / A) = lead * B
  rw [mul_assoc, mul_comm A, div_mul_cancel₀ _ hprod]

/-- The double-angle value of the lift agrees with the polynomial's phase at each point. -/
theorem exp_segmentArgumentLift {ι : Type*} [Fintype ι] {q : ℂ[X]} (roots : ι → ℂ)
    (lead : ℂ) (hfac : q = C lead * ∏ i, (X - C (roots i))) (hlead : lead ≠ 0)
    (a b : ℂ) (havoid : ∀ i, ContourAvoids a b (roots i)) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    exp (2 * (segmentArgumentLift q roots a b t : ℂ) * I) =
      (q.eval (contourPoint a b t) / (‖q.eval (contourPoint a b t)‖ : ℂ)) ^ 2 := by
  let ratios : ι → ℂ := fun i => (contourPoint a b t - roots i) / (a - roots i)
  have hza := polynomial_eval_ne_zero_of_factors roots lead hfac hlead (fun i => (havoid i).left_ne)
  have hratio i : ratios i ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr (havoid i t ht)) (sub_ne_zero.mpr (havoid i).left_ne)
  change exp (2 * (↑((q.eval a).arg + ∑ i, (ratios i).arg) : ℂ) * I) =
    squareNormalized (q.eval (contourPoint a b t))
  have hexp :
      exp (2 * (↑((q.eval a).arg + ∑ i, (ratios i).arg) : ℂ) * I) =
        exp (2 * ((q.eval a).arg : ℂ) * I) * ∏ i, exp (2 * ((ratios i).arg : ℂ) * I) := by
    rw [← Complex.exp_sum, ← exp_add]
    congr 1
    simp only [ofReal_add, ofReal_sum, Finset.mul_sum, Finset.sum_mul, add_mul, mul_add]
  rw [hexp, exp_two_mul_arg_eq_normalized_sq _ hza]
  have hprod : (∏ i, exp (2 * ((ratios i).arg : ℂ) * I)) = ∏ i, squareNormalized (ratios i) := by
    apply Finset.prod_congr rfl
    intro i _
    exact exp_two_mul_arg_eq_normalized_sq _ (hratio i)
  change squareNormalized (q.eval a) * _ = _
  rw [hprod, ← map_prod, ← map_mul, eval_along_segment_eq_product roots lead hfac a b havoid t]

/-- At the initial endpoint all factor ratios are one, so only the initial phase remains. -/
theorem segmentArgumentLift_zero {ι : Type*} [Fintype ι] (q : ℂ[X]) (roots : ι → ℂ)
    (a b : ℂ) (havoid : ∀ i, ContourAvoids a b (roots i)) :
    segmentArgumentLift q roots a b 0 = (q.eval a).arg := by
  have hu i : a - roots i ≠ 0 := sub_ne_zero.mpr (havoid i).left_ne
  simp [segmentArgumentLift, hu]

end PolynomialSystems
