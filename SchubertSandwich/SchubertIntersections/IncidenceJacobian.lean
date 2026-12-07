import SchubertSandwich.SchubertIntersections.AffineIncidence
import SchubertSandwich.SchubertIntersections.PolynomialCriticalValues
import Mathlib.Topology.Algebra.Module.Equiv.Pi

/-!
# The polynomial Jacobian of balanced open incidence

Balanced dimension identifies the incidence coordinate indices with the two
matrix-entry indices. Reindexing the proved universal projection then gives a
square polynomial map and a genuine polynomial critical equation.
-/

noncomputable section

namespace SchubertIntersections

open Schubert PolynomialSystems MeasureTheory
open scoped Classical

/-- A pair of `n` by `n` matrices has `2n²` scalar coordinates. -/
theorem card_matrixPairIndex (n : ℕ) : Fintype.card (MatrixPairIndex n) = 2 * (n * n) := by
  simp only [MatrixPairIndex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, two_mul]

/-- Match the equal-sized coordinate sets of balanced incidence and its matrix target. -/
def balancedIncidenceOutputEquiv {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    CellIncidenceIndex u v w ≃ MatrixPairIndex n :=
  Fintype.equivOfCardEq ((card_cellIncidenceIndex_of_balanced u v w hbalanced).trans
    (card_matrixPairIndex n).symm)

/-- The universal incidence projection as a square polynomial system in balanced dimension. -/
def balancedIncidencePolynomials {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    CellIncidenceIndex u v w → MvPolynomial (CellIncidenceIndex u v w) ℂ :=
  fun i => incidenceParameterPolynomials u v w (balancedIncidenceOutputEquiv u v w hbalanced i)

/-- The critical equation for the square balanced incidence projection. -/
def incidenceJacobianPolynomial {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    MvPolynomial (CellIncidenceIndex u v w) ℂ :=
  systemJacobianPolynomial (balancedIncidencePolynomials u v w hbalanced)

/-- Evaluation of the square polynomial system is the affine projection in target order. -/
theorem systemEval_balancedIncidencePolynomials {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (a : CellIncidenceIndex u v w → ℂ) :
    systemEval (balancedIncidencePolynomials u v w hbalanced) a =
      (matrixPairEntries (affineCellIncidenceParameters u v w a)) ∘
        balancedIncidenceOutputEquiv u v w hbalanced := by
  funext i
  exact congrFun (aeval_incidenceParameterPolynomials u v w a)
    (balancedIncidenceOutputEquiv u v w hbalanced i)


/-- The polynomial critical equation evaluates to the formal Jacobian determinant. -/
theorem aeval_incidenceJacobianPolynomial {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (a : CellIncidenceIndex u v w → ℂ) :
    MvPolynomial.aeval a (incidenceJacobianPolynomial u v w hbalanced) =
      (systemJacobian (balancedIncidencePolynomials u v w hbalanced) a).det :=
  aeval_systemJacobianPolynomial _ _

/-- A nonsingular incidence Jacobian makes the strict derivative a continuous linear
equivalence. -/
theorem balancedIncidence_strictEquiv {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : FinPermutation.length u + FinPermutation.length v + FinPermutation.length w =
      2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (x : CellIncidenceIndex u v w → ℂ)
    (hdet : MvPolynomial.aeval x (incidenceJacobianPolynomial u v w hb) ≠ 0) :
    ∃ A : (CellIncidenceIndex u v w → ℂ) ≃L[ℂ] (MatrixPairIndex n → ℂ),
      HasStrictFDerivAt (fun r => matrixPairEntries (affineCellIncidenceParameters u v w r))
        A.toContinuousLinearMap x := by
  let p := balancedIncidencePolynomials u v w hb
  have hJ : (systemJacobian p x).det ≠ 0 := by
    change (systemJacobian (balancedIncidencePolynomials u v w hb) x).det ≠ 0
    rw [← aeval_incidenceJacobianPolynomial]
    exact hdet
  let A := (Matrix.toLinearEquiv (Pi.basisFun ℂ (CellIncidenceIndex u v w))
    (systemJacobian p x) (isUnit_iff_ne_zero.mpr hJ)).toContinuousLinearEquiv
  let e := ContinuousLinearEquiv.piCongrLeft ℂ (fun _ : MatrixPairIndex n => ℂ)
    (balancedIncidenceOutputEquiv u v w hb)
  have hA : A.toContinuousLinearMap =
      (Matrix.mulVecLin (systemJacobian p x)).toContinuousLinearMap := by
    apply DFunLike.ext
    intro r
    rfl
  refine ⟨A.trans e, ?_⟩
  have h := (e.toContinuousLinearMap.hasStrictFDerivAt (x := systemEval p x)).comp x
    (system_hasStrictFDerivAt p x)
  have heq : (fun r => e.toContinuousLinearMap (systemEval p r)) =
      fun r => matrixPairEntries (affineCellIncidenceParameters u v w r) := by
    funext r i
    change Equiv.piCongrLeft (fun _ : MatrixPairIndex n => ℂ)
      (balancedIncidenceOutputEquiv u v w hb) (systemEval p r) i = _
    simp only [Equiv.piCongrLeft_apply, eq_rec_constant]
    rw [show p = balancedIncidencePolynomials u v w hb from rfl,
      systemEval_balancedIncidencePolynomials]
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [heq] at h
  convert! h using 1


/-- The critical values of balanced incidence are null in its matrix-entry coordinates. -/
theorem volume_balancedIncidence_criticalValues {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    volume (systemEval (balancedIncidencePolynomials u v w hbalanced) ''
      {a | MvPolynomial.aeval a (incidenceJacobianPolynomial u v w hbalanced) = 0}) = 0 := by
  simpa only [aeval_incidenceJacobianPolynomial] using
    volume_system_criticalValues (balancedIncidencePolynomials u v w hbalanced)

end SchubertIntersections
