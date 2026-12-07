import SchubertSandwich.SchubertIntersections.NonzeroLocusDensity
import SchubertSandwich.SchubertIntersections.PrincipalGoodParameters

/-! # Density of the principal opens of matrix-parameter pairs -/

namespace SchubertIntersections

/-- A nonzero matrix-entry polynomial is nonzero on a dense set of invertible pairs. -/
theorem dense_polynomialParameterOpen {n : ℕ} {p : MvPolynomial (MatrixPairIndex n) ℂ}
    (hp : p ≠ 0) : Dense (polynomialParameterOpen p) := by
  let e := generalLinearPairCoordinatesHomeomorph n
  have h := (dense_nonzeroLocus hp).preimage
    ((isOpen_invertiblePairEntryDomain n).isOpenMap_subtype_val.comp e.isOpenMap)
  change Dense {gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
      Matrix.GeneralLinearGroup (Fin n) ℂ |
    MvPolynomial.eval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0} at h
  simpa only [polynomialParameterOpen, MvPolynomial.aeval_eq_eval] using h

end SchubertIntersections
