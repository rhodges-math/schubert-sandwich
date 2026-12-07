import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableNearPairs
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableStandardParts
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmSmallParameters

/-! # Positive distance between closed definable sets -/
namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- Disjoint closed definable sets have a positive separating box radius
if one is bounded. -/
theorem exists_separating_box_radius (hK : HasQuadraticFactors K) {n : ℕ}
    (A B : PolynomiallyDefinableSet K n)
    (hA : boxClosure A.points ⊆ A.points) (hB : boxClosure B.points ⊆ B.points)
    (hdisjoint : Disjoint A.points B.points)
    {R : K} (hR : 0 < R) (hbound : ∀ x ∈ A.points, ∀ i, |x i| < R) :
    ∃ r > 0, r ∉ (nearPairRadii A B).scalars := by
  classical
  let f := infinitesimalFieldConstant K
  let η : InfinitesimalField K := (boundedInfinitesimalParameter K).val
  have hf : StrictMono f := infinitesimalFieldConstant_strictMono K
  have hη : 0 < η := boundedInfinitesimalParameter_pos K
  have hsmall : InfinitesimalOver f η := boundedParameter_infinitesimalOver K
  have hL := hasQuadraticFactors_infinitesimalField hK
  let A' := A.restrictBox (fun _ => 0) R
  have hclip : A'.points = A.points := by
    ext x
    rw [mem_restrictBox_iff]
    simp only [sub_zero]
    exact ⟨And.left, fun hx => ⟨hx, hbound x hx⟩⟩
  by_contra! hnear
  have hηmem : η ∈ ((nearPairRadii A' B).mapParameters f).scalars := by
    apply (mem_parameterScalars_iff_small hK hL f hf hη hsmall _).mpr
    intro δ hδ
    refine ⟨δ / 2, ⟨half_pos hδ, half_lt_self hδ⟩, ?_⟩
    rw [mem_nearPairRadii_iff, hclip, ← mem_nearPairRadii_iff]
    exact hnear _ (half_pos hδ)
  rw [mapParameters_nearPairRadii, mem_nearPairRadii_iff] at hηmem
  obtain ⟨b, hb, a, ha, hdist⟩ := hηmem
  have haIn : a ∈ ((A.mapParameters f).restrictBox (f ∘ fun _ => 0) (f R)).points := by
    simpa only [A', mapParameters_restrictBox] using ha
  obtain ⟨ha, haBound⟩ := (mem_restrictBox_iff _ _ _ _).mp haIn
  have ha' (i : Fin n) : BoundedOver f (a i) := ⟨R, hR, by
    have hi := haBound i
    simpa only [Function.comp_apply, map_zero, sub_zero] using hi.le⟩
  obtain ⟨x, hx⟩ := exists_standardPart_of_bounded_vector hK a ha'
  have hxA : x ∈ standardPartImage f (A.mapParameters f).points := ⟨a, ha, hx⟩
  have hxB : x ∈ standardPartImage f (B.mapParameters f).points := by
    refine ⟨b, hb, fun i => ?_⟩
    have hba : InfinitesimalOver f (b i - a i) := by
      intro r hr
      have hi : |b i - a i| < η := hdist i
      exact lt_trans hi (lt_of_le_of_lt (le_abs_self η) (hsmall r hr))
    simpa only [sub_add_sub_cancel] using hba.add (hx i)
  rw [standardPartImage_eq_boxClosure hK hL f hf hη hsmall] at hxA hxB
  exact Set.disjoint_left.mp hdisjoint (hA hxA) (hB hxB)

end RealAlgebraicSets
