import SchubertSandwich.FlagVarieties.Foundations.Schemes.AffineQuotientFlagRing

/-!
# Recovering every original affine quotient sheaf from its ring flag

The ring flag records precisely the kernels of the original labelled
quotient maps. At each step, the existing coordinate quotient sheaf is
isomorphic to the given target, and the isomorphism preserves the
source morphism rather than only its kernel or its rank.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory
universe u

namespace QuotientFlagFamily

variable (A : CommRingCat.{u}) {n : ℕ} (F : QuotientFlagFamily (Spec A) n)


/-- Recovery of the `j`-th sheaf target from its coordinate kernel. -/
def affineStepSheafIso (j : Fin (n+1)) :
    coordinateQuotientSheaf A ((F.toRingFlag A).step j) ≅ F.target j := by
  let : Epi (F.quotient j) := F.quotient_epi j
  exact affineLocallyFreeGrassmannianSheafIso A (F.quotient j)
    (n-j.val) (F.local_frames j)

/-- Recovery preserves the original rank-`n` labelled source quotient. -/
@[reassoc]
theorem affineStepSheafIso_source (j : Fin (n+1)) :
    coordinateQuotientSheafMap A ((F.toRingFlag A).step j) ≫
      (F.affineStepSheafIso A j).hom = F.quotient j := by
  let : Epi (F.quotient j) := F.quotient_epi j
  exact AffineLocallyFree.grassmannianSheafIso_source A (F.quotient j)
    (n-j.val) (F.local_frames j)

end QuotientFlagFamily
end FlagVarieties.Foundations.QuotientCharts
