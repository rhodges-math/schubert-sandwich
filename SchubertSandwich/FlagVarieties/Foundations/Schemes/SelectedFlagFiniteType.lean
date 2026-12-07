import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedFlagChartSchemeStructure
import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedChartFiniteType

/-!
# Finite-type geometry of the complete flag scheme

The incidence chart is a quotient of a polynomial ring in finitely many
variables. Finitely many such affine charts cover the glued scheme.
These facts prove local finite type, quasi-compactness and, over a Jacobson
coefficient ring, the Jacobson property used in closed-point arguments.
-/

noncomputable section
namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory
universe u
variable (R : Type u) [CommRing R] {n : ℕ}

/-- Each selected incidence chart is locally of finite type over the base ring. -/
instance SelectedFlag.incidenceChartToSpec_locallyOfFiniteType
    (a : (j : Fin (n+1)) → Fin (n-j.val) ↪ Fin n) :
    LocallyOfFiniteType (selectedFlagIncidenceChartToSpec R a) := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap R
    (MvPolynomial (FlagChartVariable n) R ⧸ selectedFlagIncidenceIdeal R a))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  change (algebraMap R
    (MvPolynomial (FlagChartVariable n) R ⧸ selectedFlagIncidenceIdeal R a)).FiniteType
  rw [RingHom.finiteType_algebraMap]
  infer_instance

variable (n)

/-- The selected flag scheme is locally of finite type over the base ring. -/
instance SelectedFlag.chartSchemeToSpec_locallyOfFiniteType :
    LocallyOfFiniteType (selectedFlagChartSchemeToSpec R n) := by
  let : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{u})
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @LocallyOfFiniteType.{u})
    (f := selectedFlagChartSchemeToSpec R n)
    (selectedFlagChartGlueData R n).openCover).mpr
  intro a
  change LocallyOfFiniteType
    (selectedFlagChartSchemeChart R n a.down ≫ selectedFlagChartSchemeToSpec R n)
  rw [selectedFlagChartSchemeChart_toSpec]
  infer_instance

/-- The underlying topological space of the selected flag scheme is compact. -/
instance selectedFlagChartScheme_compactSpace : CompactSpace (selectedFlagChartScheme R n) := by
  let C := (selectedFlagChartGlueData R n).openCover
  let : Finite C.I₀ :=
    inferInstanceAs (Finite (ULift.{u} ((j : Fin (n+1)) → Fin (n-j.val) ↪ Fin n)))
  let : ∀ a, CompactSpace (C.X a) := fun a =>
    inferInstanceAs (CompactSpace (Spec (CommRingCat.of
      (MvPolynomial (FlagChartVariable n) R ⧸ selectedFlagIncidenceIdeal R a.down))))
  exact C.compactSpace

/-- The structure morphism of the selected flag scheme is quasi-compact. -/
instance SelectedFlag.chartSchemeToSpec_quasiCompact :
    QuasiCompact (selectedFlagChartSchemeToSpec R n) := inferInstance

/-- The selected flag scheme over a Jacobson ring is a Jacobson space. -/
instance selectedFlagChartScheme_jacobsonSpace [IsJacobsonRing R] :
    JacobsonSpace (selectedFlagChartScheme R n) :=
  LocallyOfFiniteType.jacobsonSpace (selectedFlagChartSchemeToSpec R n)

end FlagVarieties.Foundations.QuotientCharts
