import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineSheafCoordinateFrames

/-!
# Finite projectivity from sheaf frames on principal opens

The local hypotheses are sheaf isomorphisms. Quasicoherence, finite
projectivity of global sections, and constant stalk rank are conclusions.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory TopologicalSpace QuotientPair
universe u
variable {R : CommRingCat.{u}} (M : (Spec R).Modules) (d : ℕ) (s : Set R)
  (hcover : IsOpenCover (fun g : s => PrimeSpectrum.basicOpen (g : R)))
  (e : ∀ g : s, M.over
      (show (Spec R).Opens from PrimeSpectrum.basicOpen (g : R)) ≅
    SheafOfModules.free
      (R := (Spec R).ringCatSheaf.over
      (show (Spec R).Opens from PrimeSpectrum.basicOpen (g : R)))
      (CoordinateIndex.{u} d))

include hcover e

/-- Principal-open coordinate frames imply quasicoherence of the sheaf. -/
theorem CoordinateSheafFrames.isQuasicoherent : M.IsQuasicoherent := by
  let (g : s) : (M.over
      (show (Spec R).Opens from PrimeSpectrum.basicOpen (g : R))).IsQuasicoherent := by
    let S := (Spec R).ringCatSheaf.over
      (show (Spec R).Opens from PrimeSpectrum.basicOpen (g : R))
    exact (SheafOfModules.isQuasicoherent S).prop_of_iso (e g).symm inferInstance
  apply SheafOfModules.IsQuasicoherent.of_coversTop M
    (fun g : s => PrimeSpectrum.basicOpen (g : R))
  exact (Opens.coversTop_iff (Spec R)
    (fun g : s => (show (Spec R).Opens from PrimeSpectrum.basicOpen (g : R)))).mpr hcover

/-- Principal-open coordinate frames make the affine global section module finite and
projective. -/
theorem CoordinateSheafFrames.finite_projective :
    Module.Finite R (sheafGlobalModule M) ∧ Module.Projective R (sheafGlobalModule M) := by
  let := CoordinateSheafFrames.isQuasicoherent M d s hcover e
  let frames := fun g : s => overCoordinateSectionFrame M _ d (e g)
  exact ⟨CoordinateSheafFrames.finite M d s hcover frames,
    CoordinateSheafFrames.projective M d s hcover frames⟩

/-- Principal-open coordinate frames of dimension d give rank d at every prime. -/
theorem CoordinateSheafFrames.rank (p : PrimeSpectrum R) :
    Module.rankAtStalk (sheafGlobalModule M) p = d := by
  let := CoordinateSheafFrames.isQuasicoherent M d s hcover e
  exact CoordinateSheafFrames.stalk_rank M d s hcover
    (fun g : s => overCoordinateSectionFrame M _ d (e g)) p

end FlagVarieties.Foundations.QuotientCharts
