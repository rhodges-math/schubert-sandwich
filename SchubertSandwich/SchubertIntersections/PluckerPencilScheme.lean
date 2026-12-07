import SchubertSandwich.SchubertIntersections.PluckerPencil
import SchubertSandwich.SchubertIntersections.ChartCriticalFunction

/-! # Algebraic closed loci for the common Plücker pencil

On each pivot chart, both translated sections are regular functions of the same
adapted frame. The complement of their chartwise nonzero loci is Zariski closed.
Intersecting its reduced ideal sheaf with the translated Schubert incidence gives
a proper family over the translating matrices and the coefficient base.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties

universe u

variable (R : Type u) [CommRing R] {n : ℕ}

/-- The normalized flag frame on the first ambient pivot chart. -/
def pencilChartFrame (pivot : Equiv.Perm (Fin n)) :
    firstChartAmbient R pivot ⟶ GLScheme R n :=
  pullback.snd _ _ ≫ bigCellSection R pivot

/-- The inverse first translating matrix on the first ambient pivot chart. -/
def pencilChartInverse₂ (pivot : Equiv.Perm (Fin n)) :
    firstChartAmbient R pivot ⟶ GLScheme R n :=
  firstChartInclusion R pivot ≫ matrix₂ R n ≫ (GrpObj.inv (X := GLOver R n)).left

/-- The inverse second translating matrix on the first ambient pivot chart. -/
def pencilChartInverse₃ (pivot : Equiv.Perm (Fin n)) :
    firstChartAmbient R pivot ⟶ GLScheme R n :=
  firstChartInclusion R pivot ≫ matrix₃ R n ≫ (GrpObj.inv (X := GLOver R n)).left

/-- Coefficients as global sections on the first ambient pivot chart. -/
def pencilChartScalar (pivot : Equiv.Perm (Fin n)) :
    R →+* Γ(firstChartAmbient R pivot, ⊤) :=
  (firstChartInclusion R pivot ≫ parameters R n ≫ pairToSpec R n).appTop.hom.comp
    (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom

/-- The regular common-frame pencil equation on the selected ambient pivot chart. -/
def pencilChartFunction (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (pivot : Equiv.Perm (Fin n)) (t : R) : Γ(firstChartAmbient R pivot, ⊤) :=
  pluckerPencil a b cut (regularMatrixOfMorphism (pencilChartInverse₂ R pivot))
    (regularMatrixOfMorphism (pencilChartInverse₃ R pivot)) (pencilChartScalar R pivot t)
    (regularMatrixOfMorphism (pencilChartFrame R pivot))

/-- The closed flag-and-matrix locus on which no pivot frame makes the pencil equation nonzero. -/
def pencilZeroLocus (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (t : R) :
    Set (ambient R n) :=
  (⋃ pivot : Equiv.Perm (Fin n), (firstChartInclusion R pivot) ''
    (firstChartAmbient R pivot).basicOpen (pencilChartFunction R a b cut pivot t))ᶜ

/-- The pencil locus is Zariski closed over every coefficient ring. -/
theorem isClosed_pencilZeroLocus (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (t : R) :
    IsClosed (pencilZeroLocus R a b cut t) := by
  apply IsOpen.isClosed_compl
  apply isOpen_iUnion
  intro pivot
  exact (firstChartInclusion R pivot).isOpenEmbedding.isOpenMap _
    ((firstChartAmbient R pivot).basicOpen (pencilChartFunction R a b cut pivot t)).isOpen

/-- The reduced ideal sheaf of the global pencil zero locus. -/
def pencilIdeal (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (t : R) :
    (ambient R n).IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal
    ⟨pencilZeroLocus R a b cut t, isClosed_pencilZeroLocus R a b cut t⟩

/-- The ideal of the common pencil on the specified translated Schubert incidence. -/
def pencilIncidenceIdeal (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (t : R) :
    (ambient R n).IdealSheafData :=
  incidenceIdeal I₁ I₂ I₃ ⊔ pencilIdeal R a b cut t

/-- The closed algebraic family defined by the incidence and the common pencil. -/
abbrev pencilIncidenceScheme (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (t : R) : Scheme.{u} :=
  (pencilIncidenceIdeal R I₁ I₂ I₃ a b cut t).subscheme

/-- Projection of the algebraic pencil family to its translating parameters. -/
def pencilProjection (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (t : R) :
    pencilIncidenceScheme R I₁ I₂ I₃ a b cut t ⟶ pairScheme R n :=
  (pencilIncidenceIdeal R I₁ I₂ I₃ a b cut t).subschemeι ≫ parameters R n

/-- The algebraic common pencil family is proper over its translating parameters. -/
instance isProper_pencilProjection (I₁ I₂ I₃ : (FlagScheme R n).IdealSheafData)
    (a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (t : R) :
    IsProper (pencilProjection R I₁ I₂ I₃ a b cut t) := by
  unfold pencilProjection parameters
  infer_instance

end SchubertIntersections.AlgebraicIncidence
