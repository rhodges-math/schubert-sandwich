import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineCoordinateSheafQuotient
import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineSheafCoordinateRefinement
import SchubertSandwich.FlagVarieties.Foundations.Flags.SplitModules
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Equal-rank affine free quotient epimorphisms

Over an affine scheme, an epimorphism of the same finite-rank coordinate
free sheaf is an isomorphism. The map on global sections is a
surjective endomorphism of a finite free module over a commutative ring;
affine quasicoherent descent reflects its inverse back to the sheaf.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory QuotientPair
universe u

/-- A surjection from the rank-`n` coordinate module onto a finite
projective module of the same stalk rank is injective as well. -/
theorem coordinate_bijective_of_equal_rank
    (A : Type u) [CommRing A] {Q : Type u} [AddCommGroup Q] [Module A Q]
    [Module.Finite A Q] [Module.Projective A Q] (n : ℕ)
    (f : (Fin n → A) →ₗ[A] Q) (hf : Function.Surjective f)
    (hrank : ∀ p : PrimeSpectrum A, Module.rankAtStalk (R := A) Q p = n) :
    Function.Bijective f := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hf)
  let : Module.Finite A (LinearMap.ker f) := FlagVarieties.Foundations.finite_kernel_of_split f s hs
  let : Module.Projective A (LinearMap.ker f) :=
    FlagVarieties.Foundations.projective_kernel_of_split f s hs
  have hker : Module.rankAtStalk (R := A) (LinearMap.ker f) = 0 := by
    funext p
    have h := FlagVarieties.Foundations.splitKernel_rankAtStalk f s hs p
    rw [hrank p] at h
    have hsrc : Module.rankAtStalk (R := A) (Fin n → A) p = n := by
      let : Nontrivial A := p.nontrivial
      rw [Module.rankAtStalk_eq_finrank_of_free]
      simp
    rw [hsrc] at h
    change Module.rankAtStalk (R := A) (LinearMap.ker f) p = 0
    omega
  have hsub : Subsingleton (LinearMap.ker f) :=
    Module.rankAtStalk_eq_zero_iff_subsingleton.mp hker
  have hbot : LinearMap.ker f = ⊥ := by
    let : Subsingleton (LinearMap.ker f) := hsub
    exact Submodule.eq_bot_of_subsingleton
  exact ⟨LinearMap.ker_eq_bot.mp hbot, hf⟩


/-- An equal-rank epimorphism to a locally framed affine target is an isomorphism. -/
theorem coordinateFreeSheaf.isIso_of_frames
    (A : CommRingCat.{u}) (n : ℕ) {M : (Spec A).Modules}
    (q : coordinateFreeSheaf (Spec A) n ⟶ M) [Epi q]
    (hfree : ∀ x : Spec A, ∃ U : (Spec A).Opens, x ∈ U ∧
      Nonempty (M.over U ≅
        SheafOfModules.free (R := (Spec A).ringCatSheaf.over U)
          (CoordinateIndex.{u} n))) : IsIso q := by
  let : M.IsQuasicoherent := LocallyCoordinateTrivial.isQuasicoherent M n hfree
  obtain ⟨hfinite, hprojective⟩ := LocallyCoordinateTrivial.finite_projective M n hfree
  let : Module.Finite A (sheafGlobalModule M) := hfinite
  let : Module.Projective A (sheafGlobalModule M) := hprojective
  have hsurj : Function.Surjective (affineCoordinateQuotientMap A q) :=
    affineCoordinateQuotientMap_surjective A q
  have hbij : Function.Bijective (affineCoordinateQuotientMap A q) :=
    coordinate_bijective_of_equal_rank A n _ hsurj
      (locally_coordinate_trivial_rank M n hfree)
  have : IsIso ((coordinateFreeGlobalIso A n).hom ≫ moduleSpecΓFunctor.map q) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr hbij
  have : IsIso (moduleSpecΓFunctor.map q) :=
    IsIso.of_isIso_comp_left (coordinateFreeGlobalIso A n).hom _
  let E := coordinateFreeSheaf (Spec A) n
  let : IsIso E.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := A) E
  let : IsIso M.fromTildeΓ :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := A) M
  have hn : (tilde.functor A).map (moduleSpecΓFunctor.map q) ≫ M.fromTildeΓ =
      E.fromTildeΓ ≫ q := Scheme.Modules.fromTildeΓNatTrans.naturality q
  have : IsIso (E.fromTildeΓ ≫ q) := by
    rw [← hn]
    exact IsIso.comp_isIso'
      (Functor.map_isIso (tilde.functor A) (moduleSpecΓFunctor.map q))
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := A) M)
  exact IsIso.of_isIso_comp_left E.fromTildeΓ q

end FlagVarieties.Foundations.QuotientCharts
