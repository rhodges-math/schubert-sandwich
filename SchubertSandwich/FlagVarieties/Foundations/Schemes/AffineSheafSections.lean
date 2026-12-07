import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineTildeTensor

/-!
# Affine sections of quasicoherent quotient sheaves

The affine section map of an epimorphism of quasicoherent sheaves
is surjective. The localization comparison below is built from the
restriction map of the given sheaf, using the canonical tilde counit.
Neither a module presentation nor sectionwise surjectivity is an input.
-/

noncomputable section


namespace FlagVarieties.Foundations.QuotientPair

open AlgebraicGeometry CategoryTheory TensorProduct TopologicalSpace Opposite

universe u

variable {R : CommRingCat.{u}}

/-- The affine global sections, with their canonical `R`-module structure. -/
abbrev sheafGlobalModule (M : (Spec R).Modules) : ModuleCat R :=
  moduleSpecΓFunctor.obj M

/-- Sections on a principal affine open carry the coefficient-ring action. -/
instance principalOpenSectionsBaseModule (M : (Spec R).Modules) (f : R) :
    Module R Γ(M, PrimeSpectrum.basicOpen f) :=
  inferInstanceAs (Module R
    ((modulesSpecToSheaf.obj M).presheaf.obj (op (PrimeSpectrum.basicOpen f))))

/-- Sections on a principal affine open are modules over its ring of functions. -/
instance (M : (Spec R).Modules) (f : R) :
    Module (PrincipalRing f) Γ(M, PrimeSpectrum.basicOpen f) :=
  (M.val.obj (op (PrimeSpectrum.basicOpen f))).isModule

/-- The section action of coefficients factors through principal-open functions. -/
instance (M : (Spec R).Modules) (f : R) :
    IsScalarTower R (PrincipalRing f) Γ(M, PrimeSpectrum.basicOpen f) :=
  IsScalarTower.of_compHom R (PrincipalRing f) Γ(M, PrimeSpectrum.basicOpen f)

/-- Affine global sections preserve an epimorphism between quasicoherent sheaves. -/
theorem sheafGlobalMap_surjective {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (q : M ⟶ N) [Epi q] :
    Function.Surjective (moduleSpecΓFunctor.map q) := by
  have : IsIso M.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  have : IsIso N.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  apply (ModuleCat.epi_iff_surjective _).mp
  apply (tilde.functor R).epi_of_epi_map
  have h : Epi ((tilde.functor R).map (moduleSpecΓFunctor.map q) ≫ N.fromTildeΓ) := by
    have hn : (tilde.functor R).map (moduleSpecΓFunctor.map q) ≫ N.fromTildeΓ =
        M.fromTildeΓ ≫ q := Scheme.Modules.fromTildeΓNatTrans.naturality q
    rw [hn]
    exact CategoryTheory.epi_comp M.fromTildeΓ q
  exact (epi_comp_iff_of_isIso _ N.fromTildeΓ).mp h

/-- The global-to-principal-open restriction map. -/
def sheafToPrincipal (M : (Spec R).Modules) (f : R) :
    sheafGlobalModule M →ₗ[R] Γ(M, PrimeSpectrum.basicOpen f) :=
  ((modulesSpecToSheaf.obj M).presheaf.map (homOfLE le_top).op).hom

/-- Restriction of quasicoherent affine sections to a principal open is module localization. -/
instance sheafToPrincipal_isLocalized (M : (Spec R).Modules) [M.IsQuasicoherent] (f : R) :
    IsLocalizedModule.Away f (sheafToPrincipal M f) :=
  (isIso_fromTildeΓ_iff_isLocalizing M).mp
    (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M) f


end FlagVarieties.Foundations.QuotientPair
