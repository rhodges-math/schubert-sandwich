import SchubertSandwich.SchubertIntersections.AffineIncidenceTopology
import SchubertSandwich.SchubertIntersections.PolynomialLocalInverse
import SchubertSandwich.SchubertIntersections.MatrixPairCoordinates
import SchubertSandwich.SchubertIntersections.IncidenceJacobian
import SchubertSandwich.SchubertIntersections.SchubertIncidenceCharts

/-!
# Regular points of the incidence projection

The explicit affine-open source and target charts identify the
projection with the proved square polynomial map. Its nonsingular Jacobian
points therefore give local homeomorphisms in the Schubert incidence.
-/

noncomputable section

namespace SchubertIntersections

open Schubert PolynomialSystems
open scoped Classical

/-- Cell/Borel coordinates where the polynomial projection has nonsingular Jacobian. -/
def regularCellCoordinateSet {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    Set (CellIncidenceCoordinates u v w) :=
  {c | MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
    (incidenceJacobianPolynomial u v w hbalanced) ≠ 0}

/-- The cell/Borel parameter projection is a local homeomorphism at its regular points. -/
theorem cellIncidenceParameters.isLocalHomeomorphOn_regular {n : ℕ}
    (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    IsLocalHomeomorphOn (cellIncidenceParameters (u := u) (v := v) (w := w))
      (regularCellCoordinateSet u v w hbalanced) := by
  let e := balancedIncidenceOutputEquiv u v w hbalanced
  let F := systemEval (balancedIncidencePolynomials u v w hbalanced)
  let a := cellIncidenceAffineCoordinates (u := u) (v := v) (w := w)
  let b := fun gh : Matrix.GeneralLinearGroup (Fin n) ℂ ×
    Matrix.GeneralLinearGroup (Fin n) ℂ => matrixPairEntries (gh.1.val, gh.2.val) ∘ e
  let S := regularCellCoordinateSet u v w hbalanced
  have ha : IsLocalHomeomorphOn a S :=
    (cellIncidenceAffineCoordinates.isOpenEmbedding u v w).isLocalHomeomorph.isLocalHomeomorphOn
  have hF := isLocalHomeomorphOn_systemEval_regular (balancedIncidencePolynomials u v w hbalanced)
  have hFa : IsLocalHomeomorphOn (F ∘ a) S := hF.comp ha (by
    intro c hc
    change (systemJacobian (balancedIncidencePolynomials u v w hbalanced)
      (cellIncidenceAffineCoordinates c)).det ≠ 0
    rw [← aeval_incidenceJacobianPolynomial]
    exact hc)
  have heq : b ∘ cellIncidenceParameters = F ∘ a := by
    funext c
    change matrixPairEntries ((cellIncidenceParameters c).1.val,
      (cellIncidenceParameters c).2.val) ∘ e =
      systemEval (balancedIncidencePolynomials u v w hbalanced) (cellIncidenceAffineCoordinates c)
    rw [systemEval_balancedIncidencePolynomials,
      affineCellIncidenceParameters_left_inv]
  have hba : IsLocalHomeomorphOn (b ∘ cellIncidenceParameters) S := heq.symm ▸ hFa
  have hb : IsLocalHomeomorphOn b (cellIncidenceParameters '' S) :=
    (generalLinearPairEntries.isOpenEmbedding_reindex e).isLocalHomeomorph.isLocalHomeomorphOn
  exact hba.of_comp_left hb
    (fun _ _ => (continuous_cellIncidenceParameters u v w).continuousAt)

/-- The projection is locally a homeomorphism in the incidence
at every regular cell point. -/
theorem schubertIncidenceProjection.isLocalHomeomorphOn_regular {n : ℕ}
    (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    IsLocalHomeomorphOn (schubertIncidenceProjection u v w)
      (cellIncidenceSchubertPoint '' regularCellCoordinateSet u v w hbalanced) := by
  have hcomp : IsLocalHomeomorphOn
      (schubertIncidenceProjection u v w ∘ cellIncidenceSchubertPoint)
      (regularCellCoordinateSet u v w hbalanced) :=
    cellIncidenceParameters.isLocalHomeomorphOn_regular u v w hbalanced
  exact hcomp.of_comp_right
    (cellIncidenceSchubertPoint.isOpenEmbedding u v w).isLocalHomeomorph.isLocalHomeomorphOn

end SchubertIntersections
