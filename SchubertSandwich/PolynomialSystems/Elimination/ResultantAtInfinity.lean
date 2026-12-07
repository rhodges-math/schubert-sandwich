import SchubertSandwich.PolynomialSystems.Elimination.AffineResultant
import SchubertSandwich.PolynomialSystems.Elimination.HomogenizationProducts

/-! # Resultant vanishing at common projective roots at infinity -/

namespace PolynomialSystems

open MvPolynomial Matrix

variable {K : Type*} [Field K] {n : ℕ}

private theorem eval_homogenizeAt_sum (p : MvPolynomial (Fin n) K) (m : ℕ)
    (x : Option (Fin n) → K) :
    (∑ e : TruncatedExponent (Fin n) m, p.coeff e.val *
      (aeval x (rename some (monomial e.val (1 : K))) * x none ^ (m - e.val.degree))) =
      aeval x (homogenizeAt m p) := by
  rw [homogenizeAt, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [map_mul, map_pow, aeval_rename, aeval_X, aeval_monomial,
    Algebra.algebraMap_self_apply, one_mul, mul_assoc]

variable [Infinite K]

/-- Homogenizing the affine linear form restores its first variable. -/
theorem homogenizeAt_resultantLinear (u : Option (Fin n) → K) :
    homogenizeAt 1 (resultantLinear u) =
      C (u none) * X none + ∑ i : Fin n, C (u (some i)) * X (some i) := by
  refine homogeneous_eq_of_affine_eval (homogenizeAt_isHomogeneous _ _) ?_ ?_
  · apply IsHomogeneous.add
    · simpa only [zero_add] using
        (isHomogeneous_C (Option (Fin n)) (u none)).mul (isHomogeneous_X K (none : Option (Fin n)))
    · apply IsHomogeneous.sum
      intro i _
      simpa only [zero_add] using
        (isHomogeneous_C (Option (Fin n)) (u (some i))).mul (isHomogeneous_X K (some i))
  · intro x
    rw [aeval_homogenizeAt_affine _ (resultantLinear_degree u)]
    simp only [resultantLinear, map_add, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply,
      aeval_X, projectiveLift_none, projectiveLift_some, mul_one]

private theorem evalHomo_resultantColumn_at_infinity
    (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ) (hdeg : ∀ i, (f i).totalDegree ≤ d)
    (u : Option (Fin n) → K) (x : Fin n → K)
    (hf : ∀ i, aeval (projectiveLift 0 x) (homogenizeAt d (f i)) = 0)
    (hu : ∑ i : Fin n, u (some i) * x i = 0)
    (e : TruncatedExponent (Fin n) (affineResultantDegree n d)) :
    aeval (projectiveLift 0 x) (homogenizeAt (affineResultantDegree n d)
      (affineResultantColumn f d u e)) = 0 := by
  let m := affineResultantDegree n d
  by_cases hp : (resultantExcessCoordinates e.val d).Nonempty
  · let i := resultantPivot e.val d hp
    have hremove : e.val - Finsupp.single i d + Finsupp.single i d = e.val :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (resultantPivot_degree hp))
    have hsum := congrArg (fun s : Fin n →₀ ℕ => s.sum fun _ a => a) hremove
    have hsum' : (e.val - Finsupp.single i d).sum (fun _ a => a) + d = e.val.sum (fun _ a => a) :=
      by
      simpa [Finsupp.sum_add_index'] using hsum
    have he' : e.val.sum (fun _ a => a) ≤ m := e.property
    have heq : m - d + d = m := Nat.sub_add_cancel (by omega)
    have he : (monomial (e.val - Finsupp.single i d) (1 : K)).totalDegree ≤ m - d := by
      apply (totalDegree_monomial_le _ _).trans
      change (e.val - Finsupp.single i d).sum (fun _ a => a) ≤ m - d
      exact Nat.le_sub_of_add_le (hsum'.le.trans he')
    change aeval (projectiveLift 0 x) (homogenizeAt m _) = 0
    rw [affineResultantColumn, dite_eq_left hp]
    change aeval (projectiveLift 0 x)
      (homogenizeAt m (monomial (e.val - Finsupp.single i d) 1 * f i)) = 0
    have hh := homogenizeAt_mul he (hdeg i)
    rw [heq] at hh
    rw [hh, map_mul, hf i, mul_zero]
  · have he (i : Fin n) : e.val i < d := by
      by_contra! hi
      exact hp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hs : e.val.sum (fun _ a => a) ≤ n * (d - 1) := by
      simpa [exponentBoxDegree, Nat.mul_comm] using boundedExponent_sum_le (D := fun _ => d)
        ⟨e.val, he⟩
    have hh := homogenizeAt_mul (d := n * (d - 1)) (e := 1)
      ((totalDegree_monomial_le _ _).trans hs : (monomial e.val (1 : K)).totalDegree ≤ n * (d - 1))
      (resultantLinear_degree u)
    rw [affineResultantColumn, dite_eq_right hp]
    change aeval (projectiveLift 0 x)
      (homogenizeAt (n * (d - 1) + 1) (monomial e.val 1 * resultantLinear u)) = 0
    rw [hh, map_mul, homogenizeAt_resultantLinear]
    simp only [map_add, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply,
      aeval_X, projectiveLift_none, projectiveLift_some, mul_zero, zero_add, hu]

/-- A nonzero projective common root at infinity with a vanishing linear form makes the
resultant determinant vanish. -/
theorem affineResultant_zero_of_root_at_infinity (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ)
    (hdeg : ∀ i, (f i).totalDegree ≤ d) (u : Option (Fin n) → K) (x : Fin n → K)
    (hx : x ≠ 0) (hf : ∀ i, aeval (projectiveLift 0 x) (homogenizeAt d (f i)) = 0)
    (hu : ∑ i : Fin n, u (some i) * x i = 0) : affineResultant f d u = 0 := by
  classical
  let m := affineResultantDegree n d
  let T := TruncatedExponent (Fin n) m
  let x' := projectiveLift 0 x
  let v := fun e : T => aeval x' (rename some (monomial e.val (1 : K))) *
    x' none ^ (m - e.val.degree)
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let e : T := ⟨Finsupp.single i m, by simp⟩
  have hv : v e ≠ 0 := by
    change aeval x' (rename some (monomial (Finsupp.single i m) (1 : K))) *
      x' none ^ (m - (Finsupp.single i m).degree) ≠ 0
    rw [Finsupp.degree_single, Nat.sub_self, pow_zero, mul_one]
    rw [aeval_rename]
    change aeval x (monomial (Finsupp.single i m) 1) ≠ 0
    rw [← X_pow_eq_monomial, map_pow, aeval_X]
    exact pow_ne_zero _ hi
  have hvker : (affineResultantMatrix f d u).transpose *ᵥ v = 0 := by
    funext col
    change (∑ e : T, (affineResultantColumn f d u col).coeff e.val * v e) = 0
    rw [show (∑ e : T, (affineResultantColumn f d u col).coeff e.val * v e) =
        aeval x' (homogenizeAt m (affineResultantColumn f d u col)) from
      eval_homogenizeAt_sum _ _ _]
    exact evalHomo_resultantColumn_at_infinity f d hdeg u x hf hu col
  have hdet := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hvker
    (i := e) (mem_nonZeroDivisors_iff_ne_zero.mpr hv)
  simpa only [Matrix.det_transpose, affineResultant] using hdet

end PolynomialSystems
