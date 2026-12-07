import SchubertSandwich.Paper.ConditionalBox.SlabConstraintPolynomials
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Differentiating the box map with its common denominator -/

noncomputable section

namespace Sandwich

open MvPolynomial PolynomialSystems
open scoped BigOperators

variable {d : ℕ}

/-- The rational box map is differentiable on the entire real coordinate space. -/
theorem slabBoxRationalMap_differentiable (p : Fin d → MvPolynomial (Fin d) ℝ) :
    Differentiable ℝ (slabBoxRationalMap p) := by
  intro x
  apply differentiableAt_pi.mpr
  intro i
  have hp : DifferentiableAt ℝ (fun y : Fin d → ℝ => aeval y (p i)) x :=
    (aeval_hasStrictFDerivAt (p i) x).differentiableAt
  have hq : DifferentiableAt ℝ (fun y : Fin d → ℝ => aeval y (slabBoxDenominator d)) x :=
    (aeval_hasStrictFDerivAt (slabBoxDenominator d) x).differentiableAt
  have hi : DifferentiableAt ℝ (fun y : Fin d → ℝ => (aeval y (slabBoxDenominator d))⁻¹) x :=
    (differentiableAt_inv (slabBoxDenominator_pos x).ne').comp x hq
  simpa only [slabBoxRationalMap, div_eq_mul_inv] using hp.fun_mul hi

private theorem slab_hasDerivAt_coordinate (p : MvPolynomial (Fin d) ℝ)
    (x : Fin d → ℝ) (j : Fin d) :
    HasDerivAt (fun t : ℝ => aeval (x + t • Pi.single j 1) p)
      (aeval x (pderiv j p)) 0 := by
  let e : Fin d → ℝ := Pi.single j 1
  have hl : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have h := (aeval_hasStrictFDerivAt p (x + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt 0 hl
  have he : evalDerivative p x e = aeval x (pderiv j p) := by
    rw [evalDerivative_apply]
    simp [e, Pi.single_apply, mul_ite]
  simpa only [Function.comp_def, zero_smul, add_zero, he] using h

/-- A derivative entry is the quotient-rule numerator divided by the denominator squared. -/
theorem slabBoxRationalMap_derivative (p : Fin d → MvPolynomial (Fin d) ℝ)
    (x : Fin d → ℝ) (i j : Fin d) :
    fderiv ℝ (slabBoxRationalMap p) x (Pi.single j 1) i =
      aeval x (slabBoxPartialNumerator p i j) / aeval x (slabBoxDenominator d) ^ 2 := by
  let e : Fin d → ℝ := Pi.single j 1
  have hl : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
  have hd := (slabBoxRationalMap_differentiable p).differentiableAt
    (x := x + (0 : ℝ) • e)
  have hcol := ((hasFDerivAt_pi'.mp hd.hasFDerivAt) i).comp_hasDerivAt 0 hl
  have hq : aeval (x + (0 : ℝ) • e) (slabBoxDenominator d) ≠ 0 :=
    (slabBoxDenominator_pos _).ne'
  have hquot := (slab_hasDerivAt_coordinate (p i) x j).fun_div
    (slab_hasDerivAt_coordinate (slabBoxDenominator d) x j) hq
  have he := hcol.deriv.symm.trans hquot.deriv
  simpa only [slabBoxPartialNumerator, map_sub, map_mul, slabBoxRationalMap, Function.comp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, zero_smul, add_zero, e] using he

end Sandwich
