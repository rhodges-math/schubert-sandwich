import SchubertSandwich.SchubertIntersections.AlgebraicIncidence
import SchubertSandwich.FlagVarieties.Charts.Trivialization

/-!
# Three pivot charts over algebraic incidence

Pulling back the three existing pivot charts along the fixed and inverse-
translated flag maps gives an open immersion into ambient incidence. Each
chart supplies its existing regular adapted frame through the orbit section.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties

universe u

variable (R : Type u) [CommRing R] {n : ℕ}

/-- Pull back the first flag's pivot chart. -/
abbrev firstChartAmbient (u : Equiv.Perm (Fin n)) : Scheme.{u} :=
  pullback (flagProjection R n) (bigCellChart R u)

/-- The first pivot-chart open immersion into ambient incidence. -/
abbrev firstChartInclusion (u : Equiv.Perm (Fin n)) : firstChartAmbient R u ⟶ ambient R n :=
  pullback.fst _ _

/-- Pull back the second flag's pivot chart after the first chart. -/
abbrev secondChartAmbient (u v : Equiv.Perm (Fin n)) : Scheme.{u} :=
  pullback (firstChartInclusion R u ≫ translated₂ R n) (bigCellChart R v)

/-- The second pivot chart maps to ambient incidence through the first one. -/
def secondChartInclusion (u v : Equiv.Perm (Fin n)) : secondChartAmbient R u v ⟶ ambient R n :=
  pullback.fst _ _ ≫ firstChartInclusion R u

/-- Pull back the third flag's pivot chart after the first two charts. -/
abbrev chartAmbient (u v w : Equiv.Perm (Fin n)) : Scheme.{u} :=
  pullback (secondChartInclusion R u v ≫ translated₃ R n) (bigCellChart R w)

/-- The three simultaneous pivot charts form an open subscheme of ambient incidence. -/
def chartInclusion (u v w : Equiv.Perm (Fin n)) : chartAmbient R u v w ⟶ ambient R n :=
  pullback.fst _ _ ≫ secondChartInclusion R u v

/-- Projection to the first pivot flag chart. -/
def chartFlag₁ (u v w : Equiv.Perm (Fin n)) : chartAmbient R u v w ⟶ bigCellChartScheme R u :=
  pullback.fst _ _ ≫ pullback.fst _ _ ≫ pullback.snd _ _

/-- Projection to the second pivot flag chart. -/
def chartFlag₂ (u v w : Equiv.Perm (Fin n)) : chartAmbient R u v w ⟶ bigCellChartScheme R v :=
  pullback.fst _ _ ≫ pullback.snd _ _

/-- Projection to the third pivot flag chart. -/
def chartFlag₃ (u v w : Equiv.Perm (Fin n)) : chartAmbient R u v w ⟶ bigCellChartScheme R w :=
  pullback.snd _ _

/-- The first pivot-chart inclusion is an open immersion by base change. -/
instance isOpenImmersion_firstChartInclusion (u : Equiv.Perm (Fin n)) :
    IsOpenImmersion (firstChartInclusion R u) := by infer_instance

/-- The second pivot-chart inclusion is a composite of open immersions. -/
instance isOpenImmersion_secondChartInclusion (u v : Equiv.Perm (Fin n)) :
    IsOpenImmersion (secondChartInclusion R u v) := by
  unfold secondChartInclusion
  infer_instance

/-- The simultaneous pivot-chart inclusion is an open immersion. -/
instance isOpenImmersion_chartInclusion (u v w : Equiv.Perm (Fin n)) :
    IsOpenImmersion (chartInclusion R u v w) := by
  unfold chartInclusion
  infer_instance

/-- The first chart flag is the original ambient flag. -/
theorem chartFlag₁_bigCellChart (u v w : Equiv.Perm (Fin n)) :
    chartFlag₁ R u v w ≫ bigCellChart R u = chartInclusion R u v w ≫ flagProjection R n := by
  let p₃ : chartAmbient R u v w ⟶ secondChartAmbient R u v := pullback.fst _ _
  let p₂ : secondChartAmbient R u v ⟶ firstChartAmbient R u := pullback.fst _ _
  change (p₃ ≫ p₂ ≫ pullback.snd _ _) ≫ bigCellChart R u =
    (p₃ ≫ (p₂ ≫ firstChartInclusion R u)) ≫ flagProjection R n
  have h := (pullback.condition (f := flagProjection R n) (g := bigCellChart R u)).symm
  simpa only [Category.assoc] using congrArg (fun f => p₃ ≫ p₂ ≫ f) h

/-- The second chart flag is the first inverse-translated ambient flag. -/
theorem chartFlag₂_bigCellChart (u v w : Equiv.Perm (Fin n)) :
    chartFlag₂ R u v w ≫ bigCellChart R v = chartInclusion R u v w ≫ translated₂ R n := by
  let p₃ : chartAmbient R u v w ⟶ secondChartAmbient R u v := pullback.fst _ _
  let p₂ : secondChartAmbient R u v ⟶ firstChartAmbient R u := pullback.fst _ _
  change (p₃ ≫ pullback.snd _ _) ≫ bigCellChart R v =
    (p₃ ≫ (p₂ ≫ firstChartInclusion R u)) ≫ translated₂ R n
  have h := (pullback.condition (f := firstChartInclusion R u ≫ translated₂ R n)
    (g := bigCellChart R v)).symm
  simpa only [Category.assoc] using congrArg (fun f => p₃ ≫ f) h

/-- The third chart flag is the second inverse-translated ambient flag. -/
theorem chartFlag₃_bigCellChart (u v w : Equiv.Perm (Fin n)) :
    chartFlag₃ R u v w ≫ bigCellChart R w = chartInclusion R u v w ≫ translated₃ R n := by
  simpa only [chartFlag₃, chartInclusion, Category.assoc] using
    (pullback.condition (f := secondChartInclusion R u v ≫ translated₃ R n)
      (g := bigCellChart R w)).symm

/-- The first regular adapted frame on the simultaneous pivot charts. -/
def chartFrame₁ (u v w : Equiv.Perm (Fin n)) : chartAmbient R u v w ⟶ GLScheme R n :=
  chartFlag₁ R u v w ≫ bigCellSection R u

/-- The second regular adapted frame on the simultaneous pivot charts. -/
def chartFrame₂ (u v w : Equiv.Perm (Fin n)) : chartAmbient R u v w ⟶ GLScheme R n :=
  chartFlag₂ R u v w ≫ bigCellSection R v

/-- The third regular adapted frame on the simultaneous pivot charts. -/
def chartFrame₃ (u v w : Equiv.Perm (Fin n)) : chartAmbient R u v w ⟶ GLScheme R n :=
  chartFlag₃ R u v w ≫ bigCellSection R w

end SchubertIntersections.AlgebraicIncidence
