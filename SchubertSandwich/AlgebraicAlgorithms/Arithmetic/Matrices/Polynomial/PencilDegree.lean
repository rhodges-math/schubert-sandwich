import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.ProductPencil
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.JacobianMinors

/-! # Degree bounds for a flattened characteristic pencil -/

namespace PolynomialSystems

open Matrix MvPolynomial

/-- A base polynomial uses the positive indices in the flattened ring. -/
theorem flattenUnivariate_C_eq_rename {b : ℕ} (p : MvPolynomial (Fin b) ℤ) :
    flattenUnivariate b (Polynomial.C p) = rename Fin.succ p := by
  let E := finSuccEquiv ℤ b
  have h : E.toAlgHom.comp (rename (R := ℤ) (Fin.succ : Fin b → Fin (b + 1))) =
      Polynomial.CAlgHom := by
    apply MvPolynomial.algHom_ext
    intro j
    change E (rename Fin.succ (X j)) = Polynomial.C (X j)
    rw [rename_X]
    exact finSuccEquiv_X_succ
  change E.symm (Polynomial.C p) = rename Fin.succ p
  apply E.injective
  rw [E.apply_symm_apply]
  exact (DFunLike.congr_fun h p).symm

/-- The characteristic variable alone uses index zero in the flattened ring. -/
theorem flattenUnivariate_X_eq {b : ℕ} :
    flattenUnivariate b Polynomial.X = X 0 :=
  (finSuccEquiv ℤ b).symm_apply_eq.2 finSuccEquiv_X_zero.symm

/-- The diagonal adds the new indeterminate, while every entry preserves its old variables. -/
theorem flattenedCharPencil_apply {b n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ)) (i j : Fin n) :
    flattenedCharPencil A i j =
      (if i = j then X 0 else 0) - rename Fin.succ (A i j) := by
  rw [flattenedCharPencil, RingHom.mapMatrix_apply, Matrix.map_apply]
  by_cases h : i = j
  · subst j
    rw [Matrix.charmatrix_apply_eq, map_sub, flattenUnivariate_X_eq, flattenUnivariate_C_eq_rename]
    simp
  · rw [Matrix.charmatrix_apply_ne _ _ _ h, map_neg, flattenUnivariate_C_eq_rename]
    simp [h]

/-- Flattening raises an entry degree only to make room for the characteristic variable. -/
theorem flattenedCharPencil_degree_le {b n D : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ))
    (hA : ∀ i j, (A i j).totalDegree ≤ D) (i j : Fin n) :
    (flattenedCharPencil A i j).totalDegree ≤ max 1 D := by
  rw [flattenedCharPencil_apply]
  have hOld := (totalDegree_rename_le Fin.succ (A i j)).trans (hA i j)
  have hNew : (if i = j then (X (0 : Fin (b + 1)) : MvPolynomial (Fin (b + 1)) ℤ)
      else 0).totalDegree ≤ 1 := by
    split <;> simp
  exact (totalDegree_sub _ _).trans (max_le_max hNew hOld)

/-- The determinant degree is at most the matrix size times the common pencil-entry bound. -/
theorem flattenedCharPencil_det_degree_le {b n D : ℕ}
    (A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin b) ℤ))
    (hA : ∀ i j, (A i j).totalDegree ≤ D) :
    (flattenedCharPencil A).det.totalDegree ≤ n * max 1 D := by
  simpa only [Fintype.card_fin] using
    totalDegree_det_mvPolynomial_le (flattenedCharPencil A) (flattenedCharPencil_degree_le A hA)

end PolynomialSystems
