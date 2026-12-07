import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.RingTheory.Localization.BaseChange
import SchubertSandwich.FlagVarieties.Foundations.Schemes.QuotientPairCoordinates

/-!
# Tensor comparison for associated sheaves on principal affine opens

The comparison is induced by the `tilde.toOpen` map. It identifies
scalar extension with sections of the associated sheaf and intertwines
sheaf morphisms with tensor extension. No assertion about sections
of an arbitrary epimorphism on a nonaffine open is used.
-/

noncomputable section


namespace FlagVarieties.Foundations.QuotientPair

open AlgebraicGeometry CategoryTheory TensorProduct Opposite

universe u

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (f : R)

/-- The ring of functions on the basic open set `D(f) ⊆ Spec R`. -/
abbrev PrincipalRing := Γ(Spec R, PrimeSpectrum.basicOpen f)

/-- The sections over the basic open set `D(f)` of the sheaf `M̃` associated to `M`. -/
abbrev PrincipalSections := Γ(tilde M, PrimeSpectrum.basicOpen f)

/-- The coefficient action on principal-open functions is the structure-sheaf algebra. -/
instance : Algebra R (PrincipalRing f) :=
  inferInstanceAs (Algebra R
    ((Spec.structureSheaf R).presheaf.obj (op (PrimeSpectrum.basicOpen f))))

/-- Principal-open associated sections carry the coefficient module structure. -/
instance : Module R (PrincipalSections M f) :=
  inferInstanceAs (Module R
    ((modulesSpecToSheaf.obj (tilde M)).presheaf.obj (op (PrimeSpectrum.basicOpen f))))

/-- Principal-open sections are modules over functions on the same open. -/
instance : Module (PrincipalRing f) (PrincipalSections M f) :=
  ((tilde M).val.obj (op (PrimeSpectrum.basicOpen f))).isModule

/-- Principal-open functions realize the localization of coefficients at `f`. -/
instance : IsLocalization.Away f (PrincipalRing f) :=
  inferInstanceAs (IsLocalization.Away f
    ((Spec.structureSheaf R).presheaf.obj (op (PrimeSpectrum.basicOpen f))))

/-- Coefficient multiplication on associated sections factors through principal-open functions. -/
instance : IsScalarTower R (PrincipalRing f) (PrincipalSections M f) :=
  IsScalarTower.of_compHom R (PrincipalRing f) (PrincipalSections M f)

/-- The associated-sheaf section map, with its section-module codomain explicit. -/
def principalToSections : M →ₗ[R] PrincipalSections M f :=
  (tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom

/-- Sections of the associated sheaf on a principal open realize localization
of the original module. -/
instance : IsLocalizedModule.Away f (principalToSections M f) :=
  inferInstanceAs (IsLocalizedModule.Away f
    (tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom)


variable {M} {N : ModuleCat.{u} R}


/-- The associated quotient map is also an epimorphism in the sheaf category. -/
theorem associated_map_epi (q : M ⟶ N) (hq : Function.Surjective q) : Epi (tilde.map q) := by
  let : Epi q := (ModuleCat.epi_iff_surjective q).mpr hq
  exact (tilde.functor R).map_epi q


end FlagVarieties.Foundations.QuotientPair


