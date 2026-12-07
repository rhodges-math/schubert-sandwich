import SchubertSandwich.SchubertIntersections.PluckerPencilChartEvaluation
import SchubertSandwich.SchubertIntersections.CriticalEquationEvaluation
import SchubertSandwich.SchubertIntersections.PluckerPencilCoordinates
import SchubertSandwich.SchubertIntersections.IntersectionFibers
import SchubertSandwich.SchubertIntersections.SchubertIncidenceCharts

/-! # Regular coordinates of an open-stratum pencil point

The ambient pivot chart forces every flag into its open Schubert cell. Its
regular-function determinant then evaluates to the augmented polynomial
Jacobian at the corresponding cell and Borel coordinates.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties
open Schubert.FinPermutation

attribute [local irreducible] pencilAmbientPoint pencilMainRegularRegion
  pencilIncidenceJacobian pencilJacobianSection

private theorem bigCellMatrix_of_cell {n : ℕ} (v : Equiv.Perm (Fin n))
    {P : CoordinateFlag ℂ n} (hP : InBigCell v P) (x : CellIndex v → ℂ)
    (hx : cellFlag v x = P) : bigCellMatrix hP = cellMatrix v x := by
  subst P
  exact bigCellMatrix_cellFlag v x

private theorem pencilMain_lift {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (t : ℂ) (hreg : pencilAmbientPoint t P gh (IsLocalRing.closedPoint ℂ) ∈
      pencilMainRegularRegion u v w cut hdim) :
    ∃ r : Spec (CommRingCat.of ℂ) ⟶ chartAmbient (Polynomial ℂ) u v w,
      r ≫ chartInclusion (Polynomial ℂ) u v w = pencilAmbientPoint t P gh ∧
      pointEvaluation r (pencilJacobianSection u v w v w cut hdim) ≠ 0 := by
  let I := chartInclusion (Polynomial ℂ) u v w
  let Q := pencilAmbientPoint t P gh
  let pt : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
  rw [pencilMainRegularRegion] at hreg
  obtain ⟨x, hx, hxP⟩ := hreg
  obtain ⟨r, hr⟩ := (exists_factor_iff_mem I Q pt).mpr ⟨x, hxP⟩
  have hpoint : r pt = x := by
    apply I.isOpenEmbedding.injective
    exact (congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ ambient (Polynomial ℂ) n =>
      f pt) hr).trans hxP.symm
  have hmem : r pt ∈
      (chartAmbient (Polynomial ℂ) u v w).basicOpen
        (pencilJacobianSection u v w v w cut hdim) := by
    rw [hpoint]
    exact hx
  have hsection : pointEvaluation r (pencilJacobianSection u v w v w cut hdim) ≠ 0 := by
    intro hz
    have hzero := (point_mem_zeroLocus_singleton r
      (pencilJacobianSection u v w v w cut hdim)).mpr hz
    rw [Scheme.zeroLocus_singleton] at hzero
    exact hzero hmem
  exact ⟨r, hr, hsection⟩

private theorem pencilMain_cellCoordinates {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hI : (P, gh) ∈ schubertIncidence u v w) (t : ℂ)
    (r : Spec (CommRingCat.of ℂ) ⟶ chartAmbient (Polynomial ℂ) u v w)
    (hr : r ≫ chartInclusion (Polynomial ℂ) u v w = pencilAmbientPoint t P gh) :
    ∃ c : CellIncidenceCoordinates u v w,
      cellIncidenceSchubertPoint c = ⟨(P, gh), hI⟩ ∧
      (regularMatrixOfMorphism (chartFrame₁ (Polynomial ℂ) u v w)).map
        (pointEvaluation r) = cellMatrix u c.first ∧
      (regularMatrixOfMorphism (chartFrame₂ (Polynomial ℂ) u v w)).map
        (pointEvaluation r) = cellMatrix v c.second ∧
      (regularMatrixOfMorphism (chartFrame₃ (Polynomial ℂ) u v w)).map
        (pointEvaluation r) = cellMatrix w c.third := by
  obtain ⟨hB₁, hB₂, hB₃, hM₁, hM₂, hM₃⟩ :=
    pencilChartPoint_frames u v w t P gh r hr
  let q : openCellIncidence u v w := ⟨(P, gh),
    schubertFlag_inBigCell_mem_cell u hI.1 hB₁,
    schubertFlag_inBigCell_mem_cell v hI.2.1 hB₂,
    schubertFlag_inBigCell_mem_cell w hI.2.2 hB₃⟩
  obtain ⟨c, hc⟩ := cellIncidencePoint_surjective u v w q
  have heq : (cellIncidencePoint c).val = (P, gh) := congrArg Subtype.val hc
  have hPc : cellFlag u c.first = P := congrArg Prod.fst heq
  have hGc : cellIncidenceParameters c = gh := congrArg Prod.snd heq
  have h₂ : cellFlag v c.second = inverseTranslateSecond n (P, gh) :=
    (cellIncidencePoint_secondFlag c).symm.trans (congrArg (inverseTranslateSecond n) heq)
  have h₃ : cellFlag w c.third = inverseTranslateThird n (P, gh) :=
    (cellIncidencePoint_thirdFlag c).symm.trans (congrArg (inverseTranslateThird n) heq)
  have hm₁ := hM₁.trans (bigCellMatrix_of_cell u hB₁ c.first hPc)
  have hm₂ := hM₂.trans (bigCellMatrix_of_cell v hB₂ c.second h₂)
  have hm₃ := hM₃.trans (bigCellMatrix_of_cell w hB₃ c.third h₃)
  refine ⟨c, ?_, hm₁, hm₂, hm₃⟩
  apply Subtype.ext
  exact Prod.ext hPc hGc

/-- A regular main-region point has cell/Borel coordinates with nonzero pencil Jacobian. -/
theorem pencilMain_regularCoordinates {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hI : P ∈ schubertIntersectionSet u v w gh) (t : ℂ)
    (hreg : pencilAmbientPoint t P gh (IsLocalRing.closedPoint ℂ) ∈
      pencilMainRegularRegion u v w cut hdim) :
    ∃ c : CellIncidenceCoordinates u v w,
      cellIncidenceSchubertPoint c = ⟨(P, gh), hI⟩ ∧
      MvPolynomial.aeval
        ((pencilUnitCoordinates (CellIncidenceIndex u v w)).symm
          (cellIncidenceAffineCoordinates c, t))
        (pencilIncidenceJacobian u v w v w cut hdim) ≠ 0 := by
  obtain ⟨r, hr, hsection⟩ := pencilMain_lift u v w cut hdim P gh t hreg
  obtain ⟨c, hpoint, hm₁, hm₂, hm₃⟩ := pencilMain_cellCoordinates u v w P gh hI t r hr
  obtain ⟨hG₂, hG₃, hscalar⟩ := pencilChartPoint_parameters u v w t P gh r hr
  have hGc : cellIncidenceParameters c = gh :=
    congrArg (fun q : schubertIncidence u v w => q.val.2) hpoint
  have hg₂ : (regularMatrixOfMorphism
      (chartInclusion (Polynomial ℂ) u v w ≫ matrix₂ (Polynomial ℂ) n)).map
      (pointEvaluation r) = (cellIncidenceParameters c).1.val := by
    simpa only [hGc] using hG₂
  have hg₃ : (regularMatrixOfMorphism
      (chartInclusion (Polynomial ℂ) u v w ≫ matrix₃ (Polynomial ℂ) n)).map
      (pointEvaluation r) = (cellIncidenceParameters c).2.val := by
    simpa only [hGc] using hG₃
  have hcore := map_chartAffineCoordinates (pointEvaluation r) c hm₁ hm₂ hm₃ hg₂ hg₃
  have hcoeff : (pointEvaluation r).comp
      ((chartScalarMap (R := Polynomial ℂ) u v w).comp Polynomial.C) = RingHom.id ℂ := by
    rw [← RingHom.comp_assoc, hscalar]
    ext z
    exact Polynomial.eval_C
  have hX : pointEvaluation r (chartScalarMap (R := Polynomial ℂ) u v w Polynomial.X) = t := by
    exact (congrArg (fun k : Polynomial ℂ →+* ℂ => k Polynomial.X) hscalar).trans
      Polynomial.eval_X
  have hcoords : (fun i => pointEvaluation r (pencilSourceCoordinates u v w i)) =
      (pencilUnitCoordinates (CellIncidenceIndex u v w)).symm
        (cellIncidenceAffineCoordinates c, t) := by
    funext i
    rcases i with i | ⟨⟩
    · exact congrFun hcore i
    · exact hX
  have heval : pointEvaluation r (pencilJacobianSection u v w v w cut hdim) =
      MvPolynomial.aeval
        ((pencilUnitCoordinates (CellIncidenceIndex u v w)).symm
          (cellIncidenceAffineCoordinates c, t))
        (pencilIncidenceJacobian u v w v w cut hdim) := by
    rw [pencilJacobianSection, MvPolynomial.eval₂_comp_left, hcoeff]
    change MvPolynomial.eval₂ (RingHom.id ℂ)
      (fun i => pointEvaluation r (pencilSourceCoordinates u v w i)) _ = _
    rw [hcoords]
    rfl
  refine ⟨c, hpoint, ?_⟩
  rw [← heval]
  exact hsection

end SchubertIntersections.AlgebraicIncidence
