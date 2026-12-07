import SchubertSandwich.SchubertIntersections.IncidenceJacobian

/-! # Simple points of the balanced incidence fibers

Subtracting the prescribed parameter entries from the square polynomial
projection gives the defining equations of its fiber in the incidence chart.
The projection's nonzero Jacobian makes each such point a simple root.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation PolynomialSystems
open scoped Classical

/-- The square polynomial equations of a prescribed balanced incidence fiber. -/
def incidenceFiberSystem {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    CellIncidenceIndex u v w → MvPolynomial (CellIncidenceIndex u v w) ℂ :=
  fun i => balancedIncidencePolynomials u v w hb i -
    MvPolynomial.C (matrixPairEntries (gh.1.val, gh.2.val)
      (balancedIncidenceOutputEquiv u v w hb i))

/-- Subtracting constant parameter entries leaves the incidence Jacobian unchanged. -/
theorem systemJacobian_incidenceFiberSystem {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (a : CellIncidenceIndex u v w → ℂ) :
    systemJacobian (incidenceFiberSystem u v w hb gh) a =
      systemJacobian (balancedIncidencePolynomials u v w hb) a := by
  ext i j
  simp only [systemJacobian, incidenceFiberSystem, Matrix.of_apply, map_sub,
    MvPolynomial.pderiv_C, sub_zero]

/-- A noncritical cell-incidence point is a simple root of its fiber equations. -/
theorem cellIncidenceCoordinates_isSimpleRoot {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (hb : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (c : CellIncidenceCoordinates u v w)
    (hc : MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
      (incidenceJacobianPolynomial u v w hb) ≠ 0) :
    IsSimpleRoot (incidenceFiberSystem u v w hb (cellIncidenceParameters c))
      (cellIncidenceAffineCoordinates c) := by
  constructor
  · intro i
    have heval := systemEval_balancedIncidencePolynomials u v w hb
      (cellIncidenceAffineCoordinates c)
    rw [affineCellIncidenceParameters_left_inv] at heval
    change MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
      (balancedIncidencePolynomials u v w hb i - MvPolynomial.C _) = 0
    rw [map_sub, MvPolynomial.aeval_C, sub_eq_zero]
    exact congrFun heval i
  · rw [systemJacobian_incidenceFiberSystem, ← aeval_incidenceJacobianPolynomial]
    exact hc

end SchubertIntersections
