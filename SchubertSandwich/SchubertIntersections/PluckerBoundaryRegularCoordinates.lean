import SchubertSandwich.SchubertIntersections.PluckerBoundaryEvaluation
import SchubertSandwich.SchubertIntersections.PluckerBoundaryIncidenceTopology
import SchubertSandwich.SchubertIntersections.PluckerPencilChartEvaluation

/-! # Analytic boundary coordinates from the algebraic regular chart -/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties Schubert.FinPermutation

private theorem bigCellMatrix_eq_of_flag_eq {n : ℕ} {y : Equiv.Perm (Fin n)}
    {P Q : CoordinateFlag ℂ n} (hP : InBigCell y P) (hQ : InBigCell y Q) (h : P = Q) :
    bigCellMatrix hP = bigCellMatrix hQ := by
  subst Q
  rfl

/-- A regular algebraic boundary point provides incidence coordinates with nonzero
augmented polynomial Jacobian at the given scalar parameter. -/
theorem boundaryRegularCoordinates {n : ℕ} (u y w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (p q : Fin n) (hs : MonkStep cut y (p, q))
    (hb : length u + length y + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (t : ℂ) (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hI : (P, gh) ∈ schubertIncidence u (y * Equiv.swap p q) w)
    (hreg : pencilAmbientPoint t P gh (IsLocalRing.closedPoint ℂ) ∈
      pencilBoundaryRegularRegion u y w (y * Equiv.swap p q) cut p q hb) :
    ∃ (c : CellIncidenceCoordinates u y w) (s : ℂ),
      boundaryIncidenceSchubertPoint u y w cut p q hs (c, s) = ⟨(P, gh), hI⟩ ∧
      MvPolynomial.aeval ((pencilDoubleCoordinates (CellIncidenceIndex u y w)).symm
          ((cellIncidenceAffineCoordinates c, s), t))
        (boundaryPencilJacobian u y w (y * Equiv.swap p q) w cut p q hb) ≠ 0 := by
  let R := Polynomial ℂ
  let Q := pencilAmbientPoint t P gh
  let I := chartInclusion R u y w
  let pt : Spec (CommRingCat.of ℂ) := IsLocalRing.closedPoint ℂ
  obtain ⟨z, hz, hmap⟩ := hreg
  obtain ⟨r, hr⟩ := (exists_factor_iff_mem I Q pt).mpr ⟨z, hmap⟩
  have hpt : r pt = z := I.isOpenEmbedding.injective
    ((congrArg (fun a : Spec (CommRingCat.of ℂ) ⟶ ambient R n => a pt) hr).trans hmap.symm)
  let e := pointEvaluation r
  let sec := boundaryJacobianSection u y w (y * Equiv.swap p q) w cut p q hb
  have hsec : e sec ≠ 0 := by
    intro hzero
    have hvan := (point_mem_zeroLocus_singleton r sec).mpr hzero
    rw [Scheme.zeroLocus_singleton, hpt] at hvan
    exact hvan hz
  obtain ⟨hP₁, hP₂, hP₃, hM₁, hM₂, hM₃⟩ := pencilChartPoint_frames u y w t P gh r hr
  obtain ⟨hG₂, hG₃, hscalar⟩ := pencilChartPoint_parameters u y w t P gh r hr
  let W : schubertIncidence u (y * Equiv.swap p q) w := ⟨(P, gh), hI⟩
  have hcell₁ := schubertFlag_inBigCell_mem_cell u hI.1 hP₁
  have hcell₃ := schubertFlag_inBigCell_mem_cell w hI.2.2 hP₃
  rw [← schubertSet_sdiff_boundary_eq_range] at hcell₁ hcell₃
  have hW : W ∈ Set.range (boundaryIncidenceSchubertPoint u y w cut p q hs) := by
    rw [boundaryIncidenceSchubertPoint_range]
    exact ⟨hcell₁.2, hP₂, hcell₃.2⟩
  obtain ⟨⟨c, s⟩, hc⟩ := hW
  have heq := congrArg Subtype.val hc
  have hf₁ : cellFlag u c.first = P :=
    (boundaryIncidenceSchubertPoint_first u y w cut p q hs (c, s)).symm.trans
      (congrArg Prod.fst heq)
  have hf₂ : pluckerBoundaryFlag y p q hs.1 c.second s = inverseTranslateSecond n (P, gh) :=
    (boundaryIncidenceSchubertPoint_second u y w cut p q hs (c, s)).symm.trans
      (congrArg (inverseTranslateSecond n) heq)
  have hf₃ : cellFlag w c.third = inverseTranslateThird n (P, gh) :=
    (boundaryIncidenceSchubertPoint_third u y w cut p q hs (c, s)).symm.trans
      (congrArg (inverseTranslateThird n) heq)
  have hm₁ := (hM₁.trans (bigCellMatrix_eq_of_flag_eq hP₁
    (cellFlag_inBigCell u c.first) hf₁.symm)).trans (bigCellMatrix_cellFlag u c.first)
  have hm₂ := (hM₂.trans (bigCellMatrix_eq_of_flag_eq hP₂
    (pluckerBoundaryFlag_inBigCell y p q hs.1 c.second s) hf₂.symm)).trans
      (pluckerBoundaryFlag_bigCellMatrix y p q hs.1 c.second s)
  have hm₃ := (hM₃.trans (bigCellMatrix_eq_of_flag_eq hP₃
    (cellFlag_inBigCell w c.third) hf₃.symm)).trans (bigCellMatrix_cellFlag w c.third)
  have hgp : (gh.1.val, gh.2.val) =
      affineBoundaryIncidence u y w p q (cellIncidenceAffineCoordinates c) s :=
    (congrArg (fun x => (x.2.1.val, x.2.2.val)) heq).symm.trans
      (boundaryIncidencePoint_parameters u y w cut p q hs (c, s))
  have ht : e (chartScalarMap (R := R) u y w Polynomial.X) = t :=
    (congrArg (fun f : R →+* ℂ => f Polynomial.X) hscalar).trans Polynomial.eval_X
  have hcoords := map_boundarySourceCoordinates_normal e c p q hs.values_lt s t
    hm₁ hm₂ hm₃ (hG₂.trans (congrArg Prod.fst hgp)) (hG₃.trans (congrArg Prod.snd hgp)) ht
  have hcoeff : e.comp ((chartScalarMap (R := R) u y w).comp Polynomial.C) = RingHom.id ℂ := by
    rw [← RingHom.comp_assoc, hscalar]
    ext a
    exact Polynomial.eval_C
  change e (boundaryJacobianSection u y w (y * Equiv.swap p q) w cut p q hb) ≠ 0 at hsec
  rw [map_boundaryJacobianSection u y w (y * Equiv.swap p q) w cut p q hb e _ hcoeff hcoords]
    at hsec
  exact ⟨c, s, hc, hsec⟩

end SchubertIntersections.AlgebraicIncidence
