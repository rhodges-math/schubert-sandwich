import SchubertSandwich.RealAlgebraicSets.Roadmaps.StandardPartOrder
import Mathlib.Data.Set.Card.Arithmetic

/-! # Finite limiting critical heights -/

namespace RealAlgebraicSets

open Set

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- The old heights of critical values that have bounded standard parts. -/
def limitingCriticalHeights (hK : HasQuadraticFactors K) (critical : Set (InfinitesimalField K)) :
    Set K :=
  infinitesimalStandardPart hK '' {z : boundedInfinitesimalSubring K | z.val ∈ critical}

/-- A finite critical set has no more limiting heights than elements. -/
theorem finite_limitingCriticalHeights (hK : HasQuadraticFactors K) {critical : Set
    (InfinitesimalField K)}
    (hfinite : critical.Finite) :
    (limitingCriticalHeights hK critical).Finite ∧ (limitingCriticalHeights hK critical).ncard ≤
      critical.ncard := by
  let T := {z : boundedInfinitesimalSubring K | z.val ∈ critical}
  have hT : T.Finite := hfinite.preimage (Subtype.val_injective.injOn)
  refine ⟨hT.image _, (Set.ncard_image_le hT).trans ?_⟩
  rw [← Set.ncard_image_of_injective T (f := (Subtype.val : boundedInfinitesimalSubring K → _))
    Subtype.val_injective]
  exact ncard_le_ncard (by rintro _ ⟨z, hz, rfl⟩; exact hz) hfinite

/-- In a band with a single limiting critical height, the raw critical
heights in the infinitesimally widened band all lie near that height. -/
theorem critical_height_near_unique_limit (hK : HasQuadraticFactors K)
    (critical : Set (InfinitesimalField K)) {a b c : K}
    (hunique : limitingCriticalHeights hK critical ∩ Icc a b ⊆ {c})
    {η : InfinitesimalField K} (hη : 0 ≤ η) (hηsmall : InfinitesimalOver
      (infinitesimalFieldConstant K) η)
    (h : InfinitesimalField K) (hh : h ∈ critical)
    (hI : h ∈ Icc (infinitesimalFieldConstant K a - η) (infinitesimalFieldConstant K b + η)) :
    InfinitesimalOver (infinitesimalFieldConstant K) (h - infinitesimalFieldConstant K c) := by
  let f := infinitesimalFieldConstant K
  let hf := infinitesimalFieldConstant_strictMono K
  have hη' := hηsmall 1 one_pos
  rw [abs_of_nonneg hη, map_one] at hη'
  have ha : f (a - 1) ≤ h := by rw [map_sub, map_one]; linarith [hI.1]
  have hb : h ≤ f (b + 1) := by rw [map_add, map_one]; linarith [hI.2]
  let N := |a| + |b| + 1
  have hN : 0 < N := add_pos_of_nonneg_of_pos (add_nonneg (abs_nonneg _) (abs_nonneg _)) one_pos
  have hlow : -f N ≤ h := by
    rw [← map_neg]
    exact (hf.monotone
      (show -N ≤ a - 1 by dsimp [N]; linarith [neg_abs_le a, abs_nonneg b])).trans ha
  have hhigh : h ≤ f N := hb.trans
    (hf.monotone (show b + 1 ≤ N by dsimp [N]; linarith [le_abs_self b, abs_nonneg a]))
  let z : boundedInfinitesimalSubring K := ⟨h, ⟨N, hN, abs_le.mpr ⟨hlow, hhigh⟩⟩⟩
  let v := infinitesimalStandardPart hK z
  have hv : InfinitesimalOver f (h - f v) := infinitesimalStandardPart_spec hK z
  have hlo : InfinitesimalOver f (f a - η - f a) := by simpa only [sub_sub_cancel_left]
    using hηsmall.neg
  have hhi : InfinitesimalOver f (f b + η - f b) := by simpa only [add_sub_cancel_left]
    using hηsmall
  have hbetween : v ∈ Icc a b :=
    ⟨le_of_infinitesimally_near_le hK hlo hv hI.1, le_of_infinitesimally_near_le hK hv hhi hI.2⟩
  have hlim : v ∈ limitingCriticalHeights hK critical := ⟨z, hh, rfl⟩
  have he : v = c := hunique ⟨hlim, hbetween⟩
  exact he ▸ hv

end RealAlgebraicSets
