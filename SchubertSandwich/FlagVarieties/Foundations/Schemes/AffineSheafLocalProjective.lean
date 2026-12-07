import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineQuotientSheafPresentation
import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineQuotientProjectiveLine
import SchubertSandwich.FlagVarieties.Foundations.Schemes.QuotientPairCoverIndependence
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Localization

/-!
# Finite projectivity from principal section frames

For a quasicoherent sheaf on `Spec R`, a covering family of rank-one
frames of its principal-open section modules implies that its
affine section module is finite projective of stalk rank one.
The tensor/restriction comparison is proved in `AffineSheafSections`;
no finite-projectivity or rank assertion is an input here.
-/

noncomputable section


namespace FlagVarieties.Foundations.QuotientPair

open AlgebraicGeometry CategoryTheory TensorProduct TopologicalSpace

universe u

variable {R : CommRingCat.{u}} (M : (Spec R).Modules) [M.IsQuasicoherent]
  (s : Set R) (hcover : IsOpenCover (fun g : s => PrimeSpectrum.basicOpen (g : R)))
  (frame : ∀ g : s, Γ(M, PrimeSpectrum.basicOpen (g : R)) ≃ₗ[PrincipalRing (g : R)]
    PrincipalRing (g : R))

include hcover in
/-- The scalars of a principal-open frame cover generate the unit ideal. -/
theorem principalFrame_span_top : Ideal.span s = ⊤ := by
  have h := PrimeSpectrum.iSup_basicOpen_eq_top_iff.mp hcover
  simpa only [Subtype.range_coe_subtype, Set.ofPred_mem_eq] using h

include hcover frame


end FlagVarieties.Foundations.QuotientPair
