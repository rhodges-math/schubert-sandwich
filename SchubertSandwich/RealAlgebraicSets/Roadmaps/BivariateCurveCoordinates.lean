import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Two-variable polynomials embedded in curve graph coordinates

The first two graph coordinates are the root parameter and the curve
parameter. The coefficient variable is the curve parameter, and the
outer variable is the root parameter.
-/

namespace RealAlgebraicSets

open Polynomial

variable {R : Type*} [CommSemiring R] [Nontrivial R]

private theorem totalDegree_equivMvPolynomial_C_le (q : Polynomial R) :
    (Bivariate.equivMvPolynomial R (C q)).totalDegree ≤ q.natDegree := by
  conv_lhs => rw [q.as_sum_support]
  simp only [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow,
    Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X]
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    simpa only [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X_pow, zero_add] using
      le_natDegree_of_mem_supp j hj)

/-- Bounds on each bivariate degree add to give a total-degree bound. -/
theorem totalDegree_equivMvPolynomial_le (p : Polynomial (Polynomial R)) {N M : ℕ}
    (hN : p.natDegree ≤ N) (hM : ∀ j, (p.coeff j).natDegree ≤ M) :
    (Bivariate.equivMvPolynomial R p).totalDegree ≤ M + N := by
  conv_lhs => rw [p.as_sum_support]
  simp only [map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j hj
  simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Bivariate.equivMvPolynomial_X]
  apply (MvPolynomial.totalDegree_mul _ _).trans
  rw [MvPolynomial.totalDegree_X_pow]
  exact Nat.add_le_add ((totalDegree_equivMvPolynomial_C_le _).trans (hM j))
    ((le_natDegree_of_mem_supp j hj).trans hN)

private def branchCoords (k : ℕ) : Fin 2 → Fin (k + 1 + 1) :=
  ![(0 : Fin (k + 1)).succ, 0]

/-- Write a bivariate curve polynomial in the full graph coordinates. -/
noncomputable def bivariateCurveCoordinates (k : ℕ) (p : Polynomial (Polynomial R)) :
    MvPolynomial (Fin (k + 1 + 1)) R :=
  MvPolynomial.rename (branchCoords k) (Bivariate.equivMvPolynomial R p)

/-- Embedding the two coordinates preserves the total-degree bound. -/
theorem totalDegree_bivariateCurveCoordinates_le (k : ℕ) (p : Polynomial (Polynomial R))
    {N M : ℕ} (hN : p.natDegree ≤ N) (hM : ∀ j, (p.coeff j).natDegree ≤ M) :
    (bivariateCurveCoordinates k p).totalDegree ≤ M + N :=
  (MvPolynomial.totalDegree_rename_le _ _).trans (totalDegree_equivMvPolynomial_le p hN hM)

omit [Nontrivial R] in
private theorem eval_equivMvPolynomial (t u : R) (p : Polynomial (Polynomial R)) :
    MvPolynomial.eval ![t, u] (Bivariate.equivMvPolynomial R p) = p.evalEval t u := by
  have h : (MvPolynomial.aeval ![t, u]).comp (Bivariate.equivMvPolynomial R).toAlgHom =
      aevalAeval t u := by
    apply (aevalAevalEquiv R R).symm.injective
    simp [aevalAevalEquiv]
  rw [← MvPolynomial.aeval_eq_eval, ← coe_aevalAeval_eq_evalEval]
  exact congrArg (fun h : Polynomial (Polynomial R) →ₐ[R] R => h p) h

omit [Nontrivial R] in
/-- The coordinates evaluate to the original bivariate value. -/
theorem eval_bivariateCurveCoordinates {k : ℕ} (p : Polynomial (Polynomial R))
    (t u : R) (x : Fin k → R) :
    MvPolynomial.eval (Fin.cons u (Fin.cons t x)) (bivariateCurveCoordinates k p) =
      p.evalEval t u := by
  change MvPolynomial.aeval (Fin.cons u (Fin.cons t x))
    (MvPolynomial.rename (branchCoords k) (Bivariate.equivMvPolynomial R p)) = _
  rw [MvPolynomial.aeval_rename]
  have hcoords : Fin.cons u (Fin.cons t x) ∘ branchCoords k = ![t, u] := by
    funext j
    fin_cases j <;> rfl
  rw [hcoords]
  exact eval_equivMvPolynomial t u p

end RealAlgebraicSets
