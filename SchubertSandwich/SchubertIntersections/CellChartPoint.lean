import SchubertSandwich.SchubertIntersections.ChartPointEvaluation
import SchubertSandwich.SchubertIntersections.CellIncidenceCoordinates

/-!
# Complex points in the simultaneous incidence charts

An cell-incidence point lifts to the three existing pivot charts. The
three chart projections recover precisely the three normalized cell flags.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties

/-- Three flags in their pivot charts lift a complex ambient point over any coefficient base. -/
theorem exists_chartPoint_of_flags {R : Type} [CommRing R] [Algebra R ℂ]
    {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (t : Spec (CommRingCat.of ℂ) ⟶ ambient R n)
    (P₁ P₂ P₃ : CoordinateFlag ℂ n)
    (hP₁ : InBigCell u P₁) (hP₂ : InBigCell v P₂) (hP₃ : InBigCell w P₃)
    (ht₁ : t ≫ flagProjection R n = FlagScheme.ofRingFlag R P₁)
    (ht₂ : t ≫ translated₂ R n = FlagScheme.ofRingFlag R P₂)
    (ht₃ : t ≫ translated₃ R n = FlagScheme.ofRingFlag R P₃) :
    ∃ q : Spec (CommRingCat.of ℂ) ⟶ chartAmbient R u v w,
      q ≫ chartInclusion R u v w = t ∧
      q ≫ chartFlag₁ R u v w =
        Spec.map (CommRingCat.ofHom (bigCellPoint R hP₁).toRingHom) ∧
      q ≫ chartFlag₂ R u v w =
        Spec.map (CommRingCat.ofHom (bigCellPoint R hP₂).toRingHom) ∧
      q ≫ chartFlag₃ R u v w =
        Spec.map (CommRingCat.ofHom (bigCellPoint R hP₃).toRingHom) := by
  let s₁ : Spec (CommRingCat.of ℂ) ⟶ bigCellChartScheme R u :=
    Spec.map (CommRingCat.ofHom (bigCellPoint R hP₁).toRingHom)
  let s₂ : Spec (CommRingCat.of ℂ) ⟶ bigCellChartScheme R v :=
    Spec.map (CommRingCat.ofHom (bigCellPoint R hP₂).toRingHom)
  let s₃ : Spec (CommRingCat.of ℂ) ⟶ bigCellChartScheme R w :=
    Spec.map (CommRingCat.ofHom (bigCellPoint R hP₃).toRingHom)
  have hc₁ : t ≫ flagProjection R n = s₁ ≫ bigCellChart R u :=
    ht₁.trans (spec_bigCellPoint_bigCellChart hP₁).symm
  let l₁ : Spec (CommRingCat.of ℂ) ⟶ firstChartAmbient R u := pullback.lift t s₁ hc₁
  have hl₁ : l₁ ≫ firstChartInclusion R u = t := pullback.lift_fst _ _ _
  have hc₂ : l₁ ≫ (firstChartInclusion R u ≫ translated₂ R n) =
      s₂ ≫ bigCellChart R v := by
    rw [← Category.assoc, hl₁]
    exact ht₂.trans (spec_bigCellPoint_bigCellChart hP₂).symm
  let l₂ : Spec (CommRingCat.of ℂ) ⟶ secondChartAmbient R u v := pullback.lift l₁ s₂ hc₂
  have hl₂ : l₂ ≫ secondChartInclusion R u v = t := by
    rw [secondChartInclusion, pullback.lift_fst_assoc, hl₁]
  have hc₃ : l₂ ≫ (secondChartInclusion R u v ≫ translated₃ R n) =
      s₃ ≫ bigCellChart R w := by
    rw [← Category.assoc, hl₂]
    exact ht₃.trans (spec_bigCellPoint_bigCellChart hP₃).symm
  let q : Spec (CommRingCat.of ℂ) ⟶ chartAmbient R u v w := pullback.lift l₂ s₃ hc₃
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · rw [chartInclusion, pullback.lift_fst_assoc, hl₂]
  · rw [chartFlag₁, pullback.lift_fst_assoc, pullback.lift_fst_assoc, pullback.lift_snd]
  · rw [chartFlag₂, pullback.lift_fst_assoc, pullback.lift_snd]
  · exact pullback.lift_snd _ _ _

/-- A cell-incidence point lifts simultaneously to all three pivot charts. -/
theorem exists_cellChartPoint {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    ∃ q : Spec (CommRingCat.of ℂ) ⟶ chartAmbient ℂ u v w,
      q ≫ chartInclusion ℂ u v w = ambientPoint (cellFlag u c.first)
        (cellIncidenceParameters c).1 (cellIncidenceParameters c).2 ∧
      q ≫ chartFlag₁ ℂ u v w =
        Spec.map (CommRingCat.ofHom (bigCellPoint ℂ (cellFlag_inBigCell u c.first)).toRingHom) ∧
      q ≫ chartFlag₂ ℂ u v w =
        Spec.map (CommRingCat.ofHom (bigCellPoint ℂ (cellFlag_inBigCell v c.second)).toRingHom) ∧
      q ≫ chartFlag₃ ℂ u v w =
        Spec.map (CommRingCat.ofHom (bigCellPoint ℂ (cellFlag_inBigCell w c.third)).toRingHom) := by
  let g := (cellIncidenceParameters c).1
  let h := (cellIncidenceParameters c).2
  let t := ambientPoint (cellFlag u c.first) g h
  let s₁ : Spec (CommRingCat.of ℂ) ⟶ bigCellChartScheme ℂ u :=
    Spec.map (CommRingCat.ofHom (bigCellPoint ℂ (cellFlag_inBigCell u c.first)).toRingHom)
  let s₂ : Spec (CommRingCat.of ℂ) ⟶ bigCellChartScheme ℂ v :=
    Spec.map (CommRingCat.ofHom (bigCellPoint ℂ (cellFlag_inBigCell v c.second)).toRingHom)
  let s₃ : Spec (CommRingCat.of ℂ) ⟶ bigCellChartScheme ℂ w :=
    Spec.map (CommRingCat.ofHom (bigCellPoint ℂ (cellFlag_inBigCell w c.third)).toRingHom)
  have hc₁ : t ≫ flagProjection ℂ n = s₁ ≫ bigCellChart ℂ u :=
    (ambientPoint_flagProjection _ g h).trans
      (spec_bigCellPoint_bigCellChart (cellFlag_inBigCell u c.first)).symm
  let l₁ : Spec (CommRingCat.of ℂ) ⟶ firstChartAmbient ℂ u := pullback.lift t s₁ hc₁
  have hl₁ : l₁ ≫ firstChartInclusion ℂ u = t := pullback.lift_fst _ _ _
  have ht₂ : t ≫ translated₂ ℂ n = FlagScheme.ofRingFlag ℂ (cellFlag v c.second) :=
    (ambientPoint_translated₂ _ g h).trans
      (congrArg (FlagScheme.ofRingFlag ℂ)
        (cellFlag_inv_transport_frame_mul u v c.first c.second c.secondBorel))
  have hc₂ : l₁ ≫ (firstChartInclusion ℂ u ≫ translated₂ ℂ n) =
      s₂ ≫ bigCellChart ℂ v := by
    rw [← Category.assoc, hl₁]
    exact ht₂.trans (spec_bigCellPoint_bigCellChart (cellFlag_inBigCell v c.second)).symm
  let l₂ : Spec (CommRingCat.of ℂ) ⟶ secondChartAmbient ℂ u v := pullback.lift l₁ s₂ hc₂
  have hl₂ : l₂ ≫ secondChartInclusion ℂ u v = t := by
    rw [secondChartInclusion, pullback.lift_fst_assoc, hl₁]
  have ht₃ : t ≫ translated₃ ℂ n = FlagScheme.ofRingFlag ℂ (cellFlag w c.third) :=
    (ambientPoint_translated₃ _ g h).trans
      (congrArg (FlagScheme.ofRingFlag ℂ)
        (cellFlag_inv_transport_frame_mul u w c.first c.third c.thirdBorel))
  have hc₃ : l₂ ≫ (secondChartInclusion ℂ u v ≫ translated₃ ℂ n) =
      s₃ ≫ bigCellChart ℂ w := by
    rw [← Category.assoc, hl₂]
    exact ht₃.trans (spec_bigCellPoint_bigCellChart (cellFlag_inBigCell w c.third)).symm
  let q : Spec (CommRingCat.of ℂ) ⟶ chartAmbient ℂ u v w := pullback.lift l₂ s₃ hc₃
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · rw [chartInclusion, pullback.lift_fst_assoc, hl₂]
  · rw [chartFlag₁, pullback.lift_fst_assoc, pullback.lift_fst_assoc, pullback.lift_snd]
  · rw [chartFlag₂, pullback.lift_fst_assoc, pullback.lift_snd]
  · exact pullback.lift_snd _ _ _

/-- The unique simultaneous chart lift of a cell-incidence point. -/
def cellChartPoint {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) : Spec (CommRingCat.of ℂ) ⟶ chartAmbient ℂ u v w :=
  (exists_cellChartPoint c).choose

/-- The simultaneous chart lift recovers its ambient cell-incidence point. -/
theorem cellChartPoint_chartInclusion {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    cellChartPoint c ≫ chartInclusion ℂ u v w = ambientPoint (cellFlag u c.first)
      (cellIncidenceParameters c).1 (cellIncidenceParameters c).2 :=
  (exists_cellChartPoint c).choose_spec.1

/-- The first pivot-chart projection classifies the first normalized cell flag. -/
theorem cellChartPoint_chartFlag₁ {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    cellChartPoint c ≫ chartFlag₁ ℂ u v w =
      Spec.map (CommRingCat.ofHom (bigCellPoint ℂ (cellFlag_inBigCell u c.first)).toRingHom) :=
  (exists_cellChartPoint c).choose_spec.2.1

/-- The second pivot-chart projection classifies the second normalized cell flag. -/
theorem cellChartPoint_chartFlag₂ {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    cellChartPoint c ≫ chartFlag₂ ℂ u v w =
      Spec.map (CommRingCat.ofHom (bigCellPoint ℂ (cellFlag_inBigCell v c.second)).toRingHom) :=
  (exists_cellChartPoint c).choose_spec.2.2.1

/-- The third pivot-chart projection classifies the third normalized cell flag. -/
theorem cellChartPoint_chartFlag₃ {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w) :
    cellChartPoint c ≫ chartFlag₃ ℂ u v w =
      Spec.map (CommRingCat.ofHom (bigCellPoint ℂ (cellFlag_inBigCell w c.third)).toRingHom) :=
  (exists_cellChartPoint c).choose_spec.2.2.2

end SchubertIntersections.AlgebraicIncidence
