import SchubertSandwich.SchubertIntersections.PluckerPencilChartTransfer
import SchubertSandwich.SchubertIntersections.PluckerPencilCoordinates
import SchubertSandwich.SchubertIntersections.PluckerCellIncidenceEquation
import SchubertSandwich.SchubertIntersections.AffineIncidenceTopology

/-! # Regular projection charts on the open incidence stratum

The ordinary cell-incidence chart and its affine coordinates are open
embeddings. Their common pencil section is therefore locally parameterized
by the scalar whenever the augmented polynomial determinant is nonzero.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Topology Schubert.FinPermutation PolynomialSystems
open scoped Classical

private local instance pencilSourceDecEq {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    DecidableEq (PencilSourceIndex u v w) := Classical.decEq _

attribute [local irreducible] pencilIncidenceSquarePolynomials pluckerPencilSet

/-- A regular augmented cell coordinate gives a local chart for the fixed-pair pencil projection. -/
theorem pencilMain_point_regular {n : ℕ} (u v w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (z : pluckerPencilSpace a b cut (gh.1⁻¹).val (gh.2⁻¹).val
      (schubertIntersectionSet u v w gh)) (c : CellIncidenceCoordinates u v w)
    (hfirst : cellFlag u c.first = z.val.1) (hpair : cellIncidenceParameters c = gh)
    (hjac : MvPolynomial.aeval
      ((pencilUnitCoordinates (CellIncidenceIndex u v w)).symm
        (cellIncidenceAffineCoordinates c, z.val.2))
      (pencilIncidenceJacobian u v w a b cut hdim) ≠ 0) :
    ∃ chart : OpenPartialHomeomorph
        (pluckerPencilSpace a b cut (gh.1⁻¹).val (gh.2⁻¹).val
          (schubertIntersectionSet u v w gh)) ℂ,
      z ∈ chart.source ∧
        pluckerPencilProjection a b cut (gh.1⁻¹).val (gh.2⁻¹).val
          (schubertIntersectionSet u v w gh) = chart := by
  let p := pencilIncidenceSquarePolynomials u v w a b cut hdim
  let e := pencilIncidenceTargetCoordinates u v w hdim
  let j : CellIncidenceCoordinates u v w × ℂ → PencilSourceIndex u v w → ℂ :=
    fun d => (pencilUnitCoordinates (CellIncidenceIndex u v w)).symm
      (cellIncidenceAffineCoordinates d.1, d.2)
  let i : CellIncidenceCoordinates u v w × ℂ → schubertIncidence u v w × ℂ :=
    fun d => (cellIncidenceSchubertPoint d.1, d.2)
  have hj : IsOpenEmbedding j :=
    (pencilUnitCoordinates (CellIncidenceIndex u v w)).symm.toHomeomorph.isOpenEmbedding.comp
      ((cellIncidenceAffineCoordinates.isOpenEmbedding u v w).prodMap IsOpenEmbedding.id)
  have hi : IsOpenEmbedding i :=
    (cellIncidenceSchubertPoint.isOpenEmbedding u v w).prodMap IsOpenEmbedding.id
  have hparams : ∀ d, (e (systemEval p (j d))).1.1 =
      matrixPairEntries ((i d).1.val.2.1.val, (i d).1.val.2.2.val) := by
    intro d
    change (pencilIncidenceTargetCoordinates u v w hdim
      (systemEval (pencilIncidenceSquarePolynomials u v w a b cut hdim)
        ((pencilUnitCoordinates (CellIncidenceIndex u v w)).symm
          (cellIncidenceAffineCoordinates d.1, d.2)))).1.1 = _
    rw [pencilIncidenceSystem_product, affineCellIncidenceParameters_left_inv]
    rfl
  have hscalar : ∀ d, (e (systemEval p (j d))).2 = (i d).2 := by
    intro d
    exact congrArg Prod.snd (pencilIncidenceSystem_product u v w a b cut hdim
      (cellIncidenceAffineCoordinates d.1) d.2)
  have hzero : ∀ d, (i d).1.val.2 = gh →
      ((e (systemEval p (j d))).1.2 = 0 ↔
        (i d).1.val.1 ∈ pluckerPencilSet a b cut (gh.1⁻¹).val (gh.2⁻¹).val (i d).2) := by
    intro d hd
    change (pencilIncidenceTargetCoordinates u v w hdim
      (systemEval (pencilIncidenceSquarePolynomials u v w a b cut hdim)
        ((pencilUnitCoordinates (CellIncidenceIndex u v w)).symm
          (cellIncidenceAffineCoordinates d.1, d.2)))).1.2 = 0 ↔ _
    rw [pencilIncidenceSystem_product]
    change affineClearedPencil u v w a b cut (cellIncidenceAffineCoordinates d.1) d.2 = 0 ↔
      cellFlag u d.1.first ∈ pluckerPencilSet a b cut (gh.1⁻¹).val (gh.2⁻¹).val d.2
    change cellIncidenceParameters d.1 = gh at hd
    rw [← hd]
    exact (cellIncidencePoint_pencil_iff u v w a b cut d.1 d.2).symm
  have hcz : i (c, z.val.2) =
      (pencilIncidenceHomeomorph u v w a b cut (gh.1⁻¹).val (gh.2⁻¹).val gh z).val := by
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext hfirst hpair
    · rfl
  have hdet : (systemJacobian p (j (c, z.val.2))).det ≠ 0 := by
    rw [aeval_pencilIncidenceJacobian] at hjac
    exact hjac
  exact pencilChart_point_regular u v w a b cut gh p e j i hj hi
    hparams hscalar hzero z (c, z.val.2) hcz hdet

end SchubertIntersections
