import SchubertSandwich.SchubertIntersections.PluckerPencilChartTransfer
import SchubertSandwich.SchubertIntersections.PluckerPencilCoordinates
import SchubertSandwich.SchubertIntersections.PluckerBoundaryIncidenceEquation
import SchubertSandwich.SchubertIntersections.AffineIncidenceTopology

/-! # Local scalar projection in a transverse boundary incidence chart -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Topology Schubert.FinPermutation PolynomialSystems
open scoped Classical

attribute [local irreducible] boundaryPencilSquarePolynomials pluckerPencilSet

/-- A regular augmented boundary coordinate gives a local scalar chart for the pencil. -/
theorem pencilBoundary_point_regular {n : ℕ} (u y w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q))
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (z : pluckerPencilSpace a b cut (gh.1⁻¹).val (gh.2⁻¹).val
      (schubertIntersectionSet u (y * Equiv.swap p q) w gh))
    (c : CellIncidenceCoordinates u y w) (s : ℂ)
    (hpoint : boundaryIncidenceSchubertPoint u y w cut p q hs (c, s) =
      ⟨(z.val.1, gh), z.prop.1⟩)
    (hjac : MvPolynomial.aeval
      ((pencilDoubleCoordinates (CellIncidenceIndex u y w)).symm
        ((cellIncidenceAffineCoordinates c, s), z.val.2))
      (boundaryPencilJacobian u y w a b cut p q hb) ≠ 0) :
    ∃ chart : OpenPartialHomeomorph
        (pluckerPencilSpace a b cut (gh.1⁻¹).val (gh.2⁻¹).val
          (schubertIntersectionSet u (y * Equiv.swap p q) w gh)) ℂ,
      z ∈ chart.source ∧
        pluckerPencilProjection a b cut (gh.1⁻¹).val (gh.2⁻¹).val
          (schubertIntersectionSet u (y * Equiv.swap p q) w gh) = chart := by
  let : DecidableEq (BoundaryPencilSourceIndex u y w) := Classical.decEq _
  let poly := boundaryPencilSquarePolynomials u y w a b cut p q hb
  let e := boundaryPencilTargetCoordinates u y w hb
  let C := (CellIncidenceCoordinates u y w × ℂ) × ℂ
  let j : C → BoundaryPencilSourceIndex u y w → ℂ :=
    fun d => (pencilDoubleCoordinates (CellIncidenceIndex u y w)).symm
      ((cellIncidenceAffineCoordinates d.1.1, d.1.2), d.2)
  let i : C → schubertIncidence u (y * Equiv.swap p q) w × ℂ :=
    fun d => (boundaryIncidenceSchubertPoint u y w cut p q hs d.1, d.2)
  have hj : IsOpenEmbedding j :=
    (pencilDoubleCoordinates (CellIncidenceIndex u y w)).symm.toHomeomorph.isOpenEmbedding.comp
      (((cellIncidenceAffineCoordinates.isOpenEmbedding u y w).prodMap
        IsOpenEmbedding.id).prodMap IsOpenEmbedding.id)
  have hi : IsOpenEmbedding i :=
    (boundaryIncidenceSchubertPoint.isOpenEmbedding u y w cut p q hs).prodMap IsOpenEmbedding.id
  have hmap (d : C) : e (systemEval poly (j d)) =
      ((matrixPairEntries (affineBoundaryIncidence u y w p q
          (cellIncidenceAffineCoordinates d.1.1) d.1.2),
        affineBoundaryClearedPencil u y w a b cut p q
          (cellIncidenceAffineCoordinates d.1.1) d.1.2 d.2), d.2) :=
    boundaryPencilSystem_product u y w a b cut p q hs.1 hb _ _ _
  have hparams (d : C) : (e (systemEval poly (j d))).1.1 =
      matrixPairEntries ((i d).1.val.2.1.val, (i d).1.val.2.2.val) :=
    (congrArg (fun x => x.1.1) (hmap d)).trans
      (congrArg matrixPairEntries (boundaryIncidencePoint_parameters u y w cut p q hs d.1).symm)
  have hscalar (d : C) : (e (systemEval poly (j d))).2 = (i d).2 := congrArg Prod.snd (hmap d)
  have hzero (d : C) (hp : (i d).1.val.2 = gh) :
      (e (systemEval poly (j d))).1.2 = 0 ↔
        (i d).1.val.1 ∈ pluckerPencilSet a b cut (gh.1⁻¹).val (gh.2⁻¹).val (i d).2 := by
    rw [hmap]
    have hset := boundaryIncidencePoint_pencil_iff u y w a b cut p q hs d.1 d.2
    change (i d).1.val.1 ∈ pluckerPencilSet a b cut (((i d).1.val.2.1)⁻¹).val
      (((i d).1.val.2.2)⁻¹).val (i d).2 ↔ _ at hset
    rw [hp] at hset
    exact hset.symm
  have hcz : i ((c, s), z.val.2) =
      (pencilIncidenceHomeomorph u (y * Equiv.swap p q) w a b cut
        (gh.1⁻¹).val (gh.2⁻¹).val gh z).val := Prod.ext hpoint rfl
  have hdet : (systemJacobian poly (j ((c, s), z.val.2))).det ≠ 0 := by
    rw [aeval_boundaryPencilJacobian] at hjac
    exact hjac
  exact pencilChart_point_regular u (y * Equiv.swap p q) w a b cut gh poly e j i hj hi
    hparams hscalar hzero z ((c, s), z.val.2) hcz hdet

end SchubertIntersections
