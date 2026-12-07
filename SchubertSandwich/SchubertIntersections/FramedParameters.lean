import SchubertSandwich.SchubertIntersections.MatrixPairCoordinates
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Polynomial pullback under simultaneous matrix translation

Left multiplication by an invertible frame is an automorphism of the ambient
matrix-pair affine space. Pulling back a nonzero exceptional polynomial along
this translation therefore gives a nonzero polynomial in the target
entries, without restricting its evaluation to invertible matrices.
-/

noncomputable section

namespace SchubertIntersections

open scoped Classical

/-- Polynomial coordinates of simultaneous left multiplication by a fixed matrix. -/
def leftMultiplyParameterVariables {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) :
    MatrixPairIndex n → MvPolynomial (MatrixPairIndex n) ℂ :=
  Sum.elim
    (fun ij => ∑ k, MvPolynomial.C (g ij.1 k) * MvPolynomial.X (.inl (k, ij.2)))
    (fun ij => ∑ k, MvPolynomial.C (g ij.1 k) * MvPolynomial.X (.inr (k, ij.2)))

/-- Pull back a matrix-entry polynomial by simultaneous left multiplication. -/
def leftMultiplyParameterPolynomial {n : ℕ} (g : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial (MatrixPairIndex n) ℂ →ₐ[ℂ] MvPolynomial (MatrixPairIndex n) ℂ :=
  MvPolynomial.aeval (leftMultiplyParameterVariables g)

/-- The substitution coordinates evaluate to ordinary left multiplication of both matrices. -/
theorem aeval_leftMultiplyParameterVariables {n : ℕ}
    (g : Matrix (Fin n) (Fin n) ℂ) (x : MatrixPairIndex n → ℂ) :
    (fun i => MvPolynomial.aeval x (leftMultiplyParameterVariables g i)) =
      matrixPairEntries (g * (matrixPairFromEntries x).1, g * (matrixPairFromEntries x).2) := by
  funext i
  cases i with
  | inl ij =>
    simp only [leftMultiplyParameterVariables, Sum.elim_inl, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rfl
  | inr ij =>
    simp only [leftMultiplyParameterVariables, Sum.elim_inr, map_sum, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    rfl

/-- Polynomial pullback evaluates at the simultaneously translated matrix pair. -/
theorem aeval_leftMultiplyParameterPolynomial {n : ℕ}
    (g : Matrix (Fin n) (Fin n) ℂ) (p : MvPolynomial (MatrixPairIndex n) ℂ)
    (x : MatrixPairIndex n → ℂ) :
    MvPolynomial.aeval x (leftMultiplyParameterPolynomial g p) =
      MvPolynomial.aeval
        (matrixPairEntries (g * (matrixPairFromEntries x).1,
          g * (matrixPairFromEntries x).2)) p := by
  unfold leftMultiplyParameterPolynomial
  rw [MvPolynomial.comp_aeval_apply, aeval_leftMultiplyParameterVariables]

/-- Pullback by an invertible first frame preserves nonzero polynomials. -/
theorem leftMultiplyParameterPolynomial_ne_zero {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) {p : MvPolynomial (MatrixPairIndex n) ℂ}
    (hp : p ≠ 0) : leftMultiplyParameterPolynomial g.val p ≠ 0 := by
  intro hzero
  apply hp
  apply MvPolynomial.funext
  intro x
  let M := matrixPairFromEntries x
  have hgi : g.val * (g⁻¹).val = 1 := by
    exact congrArg (fun h : Matrix.GeneralLinearGroup (Fin n) ℂ => h.val) (mul_inv_cancel g)
  have h := congrArg
    (MvPolynomial.aeval (matrixPairEntries ((g⁻¹).val * M.1, (g⁻¹).val * M.2))) hzero
  rw [aeval_leftMultiplyParameterPolynomial, matrixPairFromEntries_entries,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgi, Matrix.one_mul, Matrix.one_mul] at h
  simp only [map_zero] at h
  change MvPolynomial.aeval (matrixPairEntries (matrixPairFromEntries x)) p = 0 at h
  rw [matrixPairEntries_fromEntries] at h
  simpa only [MvPolynomial.aeval_eq_eval, map_zero] using h

/-- On general-linear pairs the polynomial substitution is group multiplication. -/
theorem leftMultiplyParameterPolynomial.aeval_entries {n : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (p : MvPolynomial (MatrixPairIndex n) ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val))
        (leftMultiplyParameterPolynomial g.val p) =
      MvPolynomial.aeval (matrixPairEntries ((g * gh.1).val, (g * gh.2).val)) p := by
  rw [aeval_leftMultiplyParameterPolynomial, matrixPairFromEntries_entries]
  rfl

end SchubertIntersections
