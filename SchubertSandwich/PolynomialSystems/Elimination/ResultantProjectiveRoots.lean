import SchubertSandwich.PolynomialSystems.Elimination.ResultantAtInfinity
import SchubertSandwich.PolynomialSystems.Elimination.ResultantSpecialization
import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveLinearCover

/-! # The projective roots represented by a nonzero resultant -/

namespace PolynomialSystems

open MvPolynomial

variable {n d : ℕ}

/-- The determinant vanishes whenever the linear-form coefficients lie in the
hyperplane perpendicular to a common projective zero. -/
theorem aeval_resultant_zero_of_projective_root
    (f : Fin n → MvPolynomial (Fin n) ℂ) (hf : ∀ i, (f i).totalDegree ≤ d)
    (v u : Option (Fin n) → ℂ) (hv : v ≠ 0)
    (hzero : ∀ i, aeval v (homogenizeAt d (f i)) = 0)
    (hlinear : aeval u (projectiveLinear v) = 0) : aeval u (symbolicResultant f d) = 0 := by
  rw [aeval_symbolicResultant]
  by_cases h : v none = 0
  · let x := fun i => v (some i)
    have he : projectiveLift 0 x = v := by
      funext i
      cases i <;> simp [x, h]
    have hx : x ≠ 0 := by
      intro h0
      apply hv
      rw [← he, h0]
      funext i
      cases i <;> simp
    apply affineResultant_zero_of_root_at_infinity f d hf u x hx (fun i => he.symm ▸ hzero i)
    rw [aeval_projectiveLinear, Fintype.sum_option, h, zero_mul, zero_add] at hlinear
    simpa only [x, mul_comm] using hlinear
  · let x := fun i => v (some i) / v none
    have he : v = fun i => v none * projectiveLift 1 x i := projectiveLift_affine_eq v h
    apply affineResultant_zero_of_common_root f d hf u x
      (fun i => (aeval_homogenizeAt_eq_zero_iff _ (hf i) _ h).mp (hzero i))
    have heval := aeval_projectiveLinear (projectiveLift 1 x) u
    rw [he, projectiveLinear_scale, map_mul, aeval_C, Algebra.algebraMap_self_apply,
      mul_eq_zero] at hlinear
    have hsum := (hlinear.resolve_left h).symm.trans heval
    rw [Fintype.sum_option] at hsum
    change 0 = (1 : ℂ) * u none + ∑ i, x i * u (some i) at hsum
    simpa [resultantLinear, mul_comm] using hsum.symm

end PolynomialSystems
