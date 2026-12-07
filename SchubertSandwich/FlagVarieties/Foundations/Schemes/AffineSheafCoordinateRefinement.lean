import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineSheafCoordinateDescent

/-!
# Principal refinement of finite-rank local trivializations

All local frames are isomorphisms of the module sheaf. The affine
principal basis supplies the cover used to derive the finite projective
global-section module; no principal cover is part of the input.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory TopologicalSpace QuotientPair
universe u

/-- Restrict a coordinate frame along an open inclusion. -/
def restrictOverCoordinateFrame {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens}
    (h : V ≤ U) (d : ℕ)
    (e : M.over U ≅
      SheafOfModules.free (R := X.ringCatSheaf.over U) (CoordinateIndex.{u} d)) :
    M.over V ≅
      SheafOfModules.free (R := X.ringCatSheaf.over V) (CoordinateIndex.{u} d) :=
  ((SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).app M).symm ≪≫
    (SheafOfModules.overMap X.ringCatSheaf (homOfLE h)).mapIso
      (e ≪≫ (ModuleSheafGluing.coordinateOverFreeIso U d).symm) ≪≫
    (SheafOfModules.overFunctorMap X.ringCatSheaf (homOfLE h)).app
      (coordinateFreeSheaf X d) ≪≫ ModuleSheafGluing.coordinateOverFreeIso V d

variable {R : CommRingCat.{u}} (M : (Spec R).Modules) (d : ℕ)
  (hfree : ∀ p : Spec R, ∃ U : (Spec R).Opens, p ∈ U ∧
    Nonempty (M.over U ≅
      SheafOfModules.free (R := (Spec R).ringCatSheaf.over U) (CoordinateIndex.{u} d)))

include hfree

/-- Local coordinate trivializations refine to coordinate frames on a principal-open cover. -/
theorem exists_principal_coordinate_sheaf_frames :
    ∃ s : Set R,
      IsOpenCover (fun g : s => PrimeSpectrum.basicOpen (g : R)) ∧
      Nonempty (∀ g : s, M.over
          (show (Spec R).Opens from PrimeSpectrum.basicOpen (g : R)) ≅
        SheafOfModules.free
          (R := (Spec R).ringCatSheaf.over
          (show (Spec R).Opens from PrimeSpectrum.basicOpen (g : R)))
          (CoordinateIndex.{u} d)) := by
  let s : Set R := {g | Nonempty (M.over
      (show (Spec R).Opens from PrimeSpectrum.basicOpen g) ≅
    SheafOfModules.free (R := (Spec R).ringCatSheaf.over
      (show (Spec R).Opens from PrimeSpectrum.basicOpen g))
      (CoordinateIndex.{u} d))}
  refine ⟨s, ?_, ⟨fun g => g.property.some⟩⟩
  apply top_le_iff.mp
  intro p hp
  obtain ⟨U, hpU, ⟨e⟩⟩ := hfree p
  obtain ⟨a, ⟨_, ⟨g, rfl⟩, rfl⟩, hpg, hgU : PrimeSpectrum.basicOpen g ≤ U⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hpU U.2
  exact Opens.mem_iSup.mpr ⟨⟨g, ⟨restrictOverCoordinateFrame M hgU d e⟩⟩, hpg⟩

/-- A locally coordinate-trivial sheaf is quasicoherent. -/
theorem LocallyCoordinateTrivial.isQuasicoherent : M.IsQuasicoherent := by
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_principal_coordinate_sheaf_frames M d hfree
  exact CoordinateSheafFrames.isQuasicoherent M d s hs e

/-- The global sections of a locally coordinate-trivial affine sheaf form a finite projective
module. -/
theorem LocallyCoordinateTrivial.finite_projective :
    Module.Finite R (sheafGlobalModule M) ∧ Module.Projective R (sheafGlobalModule M) := by
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_principal_coordinate_sheaf_frames M d hfree
  exact CoordinateSheafFrames.finite_projective M d s hs e

/-- The global sections of a locally coordinate-trivial affine sheaf have the prescribed rank. -/
theorem locally_coordinate_trivial_rank (p : PrimeSpectrum R) :
    Module.rankAtStalk (sheafGlobalModule M) p = d := by
  obtain ⟨s, hs, ⟨e⟩⟩ := exists_principal_coordinate_sheaf_frames M d hfree
  exact CoordinateSheafFrames.rank M d s hs e p

end FlagVarieties.Foundations.QuotientCharts
