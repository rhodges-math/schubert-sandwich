import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineSheafLocalProjective

/-!
# Finite projectivity and rank from principal coordinate frames

This extends the rank-one section argument to every finite rank, including
zero. The frames are of sections of the given quasicoherent sheaf;
the affine module is its global-section module. Localization descent
proves finite projectivity rather than taking it as an input.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory TensorProduct TopologicalSpace QuotientPair
universe u
variable {R : CommRingCat.{u}} (M : (Spec R).Modules) [M.IsQuasicoherent]
  (d : ℕ) (s : Set R)
  (hcover : IsOpenCover (fun g : s => PrimeSpectrum.basicOpen (g : R)))
  (frame : ∀ g : s, Γ(M, PrimeSpectrum.basicOpen (g : R)) ≃ₗ[PrincipalRing (g : R)]
    (Fin d → PrincipalRing (g : R)))

include hcover frame

/-- Principal coordinate frames make the affine global section module finitely presented. -/
theorem CoordinateSheafFrames.finitePresentation :
    Module.FinitePresentation R (sheafGlobalModule M) := by
  apply Module.FinitePresentation.of_localizationSpan' s (principalFrame_span_top s hcover)
    (Rₚ := fun g : s => PrincipalRing (g : R))
    (fun g : s => sheafToPrincipal M (g : R))
  intro g
  let := Module.Finite.equiv (frame g).symm
  let := Module.Projective.of_equiv (frame g).symm
  exact Module.finitePresentation_of_projective _ _

/-- Principal coordinate frames make the affine global section module flat. -/
theorem CoordinateSheafFrames.flat :
    Module.Flat R (sheafGlobalModule M) := by
  apply Module.flat_of_isLocalized_span (R := R) R (sheafGlobalModule M) s
    (principalFrame_span_top s hcover)
    (fun g : s => Γ(M, PrimeSpectrum.basicOpen (g : R)))
    (fun g : s => sheafToPrincipal M (g : R))
  intro g
  let := IsLocalization.flat (PrincipalRing (g : R)) (Submonoid.powers (g : R))
  let := Module.Projective.of_equiv (frame g).symm
  exact Module.Flat.trans R (PrincipalRing (g : R)) _

/-- Principal coordinate frames make the affine global section module projective. -/
theorem CoordinateSheafFrames.projective :
    Module.Projective R (sheafGlobalModule M) := by
  let := CoordinateSheafFrames.finitePresentation M d s hcover frame
  let := CoordinateSheafFrames.flat M d s hcover frame
  exact Module.Flat.projective_of_finitePresentation

/-- Principal coordinate frames make the affine global section module finite. -/
theorem CoordinateSheafFrames.finite :
    Module.Finite R (sheafGlobalModule M) := by
  let := CoordinateSheafFrames.finitePresentation M d s hcover frame
  infer_instance

/-- Every stalk has the prescribed finite rank, measured in the
global-section module of the sheaf. -/
theorem CoordinateSheafFrames.stalk_rank (p : PrimeSpectrum R) :
    Module.rankAtStalk (sheafGlobalModule M) p = d := by
  have hp : p ∈ ⨆ g : s, PrimeSpectrum.basicOpen (g : R) := by rw [hcover]; trivial
  obtain ⟨g, hg⟩ := Opens.mem_iSup.mp hp
  obtain ⟨p', hp'⟩ :
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R (PrincipalRing (g : R)))) := by
    rw [PrimeSpectrum.localization_away_comap_range (PrincipalRing (g : R)) (g : R)]
    exact hg
  let := CoordinateSheafFrames.finite M d s hcover frame
  let := CoordinateSheafFrames.projective M d s hcover frame
  let : Nontrivial (PrincipalRing (g : R)) := p'.nontrivial
  rw [← hp', ← Module.rankAtStalk_isBaseChange
    (IsLocalizedModule.isBaseChange (Submonoid.powers (g : R)) (PrincipalRing (g : R))
      (sheafToPrincipal M (g : R))) p', Module.rankAtStalk_eq_of_equiv (frame g),
    Module.rankAtStalk_eq_finrank_of_free]
  simp

end FlagVarieties.Foundations.QuotientCharts
