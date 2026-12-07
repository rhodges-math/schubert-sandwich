import SchubertSandwich.PolynomialSystems.Elimination.FiniteAffineQuotient
import SchubertSandwich.PolynomialSystems.Elimination.DiagonalMomentPolynomials
import SchubertSandwich.PolynomialSystems.Elimination.HomogeneousScaling
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # No generic solution with more active constraints than variables -/

namespace PolynomialSystems

open MvPolynomial Set

variable {ι : Type*} [Fintype ι] {n d : ℕ}

private theorem aeval_homogenizeAt_momentConstraint (hd : 0 < d) (a : ℂ)
    (u : Option (Fin n) → ℂ) :
    aeval u (homogenizeAt d (diagonalMomentConstraint d a)) =
      u none ^ d + ∑ j : Fin n, a ^ (j.val + 1) * u (some j) ^ d := by
  by_cases h : u none = 0
  · rw [show u = projectiveLift 0 (fun j => u (some j)) from
      funext (fun j => by cases j <;> simp [h]), aeval_homogenizeAt_infinity]
    rw [diagonalMomentConstraint_top hd]
    simp only [projectiveLift_none, projectiveLift_some, zero_pow hd.ne', zero_add, map_sum,
      map_mul,
      aeval_C, Algebra.algebraMap_self_apply, map_pow, aeval_X]
  · rw [aeval_homogenizeAt_divide _ (diagonalMomentConstraint_degree_le _ _) _ h]
    simp only [diagonalMomentConstraint, map_add, map_one, map_sum, map_mul, aeval_C,
      Algebra.algebraMap_self_apply, map_pow, aeval_X, mul_add, mul_one, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [div_pow]
    field_simp

/-- Outside finitely many parameters, more active constraints than variables
cannot vanish at a point. -/
theorem exists_no_overdetermined_moment_zeros (hd : 0 < d)
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (haInj : Function.Injective a) (hcard : n < Fintype.card ι)
    (F : ι → MvPolynomial (Fin n) (Polynomial ℂ))
    (hdeg : ∀ t i, (specializePolynomial t (F i)).totalDegree ≤ d)
    (hbase : ∀ i, specializePolynomial 1 (F i) = diagonalMomentConstraint d (a i : ℂ)) :
    ∃ bad : Set ℂ, bad.Finite ∧
      ∀ t ∉ bad, ¬∃ x : Fin n → ℂ, ∀ i, aeval x (specializePolynomial t (F i)) = 0 := by
  let H := fun i => homogenizeAt d (F i)
  have hH (t : ℂ) (i : ι) : specializePolynomial t (H i) =
      homogenizeAt d (specializePolynomial t (F i)) :=
    map_homogenizeAt (Polynomial.evalRingHom t) d (F i)
  have hHdegree (t : ℂ) (i : ι) : (specializePolynomial t (H i)).IsHomogeneous d := by
    rw [hH]
    exact homogenizeAt_isHomogeneous _ _
  have hHbase : zeroLocus ℂ (Ideal.span (Set.range (fun i => specializePolynomial 1 (H i)))) ⊆
      ({0} : Set (Option (Fin n) → ℂ)) := by
    intro x hx
    have hZero (i : ι) : aeval x (specializePolynomial 1 (H i)) = 0 :=
      hx _ (Ideal.subset_span (Set.mem_range_self i))
    have hMoment (i : ι) : x none ^ d +
        ∑ j : Fin n, (a i : ℂ) ^ (j.val + 1) * x (some j) ^ d = 0 := by
      simpa only [hH, hbase, aeval_homogenizeAt_momentConstraint hd] using hZero i
    exact eq_zero_of_overdetermined_momentSystem a ha haInj hcard x hd hMoment
  obtain ⟨q, hq, hz⟩ := exists_projective_exception_polynomial H (fun _ => d) hHdegree 1 hHbase
  have hq₀ : q ≠ 0 := fun h => one_ne_zero (by simpa only [h, Polynomial.eval_zero] using hq.symm)
  refine ⟨{t : ℂ | q.IsRoot t}, Polynomial.finite_setOfPred_isRoot hq₀, fun t ht ⟨x, hx⟩ => ?_⟩
  have hzero := hz t ht (projectiveLift 1 x) (fun i => by
    rw [hH, aeval_homogenizeAt_affine _ (hdeg t i)]
    exact hx i)
  exact one_ne_zero (congrFun hzero none : (1 : ℂ) = 0)

end PolynomialSystems
