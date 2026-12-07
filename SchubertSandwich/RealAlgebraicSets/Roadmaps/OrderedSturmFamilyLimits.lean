import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableFamilies
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableStandardParts
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmSmallParameters

/-! # Standard-part limits of definable positive-parameter families -/
namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L]

/-- The old points in the closure of the positive-parameter family at
parameter zero. Coordinate boxes give the neighborhood description. -/
def positiveFamilyClosure {n : ℕ} (T : PolynomiallyDefinableSet K (n + 1)) : Set (Fin n → K) :=
  {x | ∀ ε : K, 0 < ε → ∀ δ : K, 0 < δ → ∃ t ∈ Ioo 0 δ,
    ∃ z ∈ (T.parameterFiber t).points, ∀ i, |z i - x i| < ε}

/-- The standard parts of the positive infinitesimal fiber coincide with
the closure at parameter zero of the old positive fibers. -/
theorem standardPartFiber_eq_positiveClosure
    (hK : HasQuadraticFactors K) (hL : HasQuadraticFactors L) (f : K →+* L) (hf : StrictMono f)
    {η : L} (hη : 0 < η) (hηsmall : InfinitesimalOver f η)
    {n : ℕ} (T : PolynomiallyDefinableSet K (n + 1)) :
    standardPartImage f ((T.mapParameters f).parameterFiber η).points = positiveFamilyClosure
      T := by
  let T' := T.mapParameters f
  ext x
  rw [mem_standardPartImage_iff_neighborhood hL f hf hη hηsmall]
  change (∀ ε : K, 0 < ε → f ε ∈ ((T'.parameterFiber η).radiusQuery (f ∘ x)).scalars) ↔
    ∀ ε : K, 0 < ε → ∀ δ : K, 0 < δ → ∃ t ∈ Ioo 0 δ,
      ∃ z ∈ (T.parameterFiber t).points, ∀ i, |z i - x i| < ε
  apply forall_congr'
  intro ε
  apply imp_congr_right
  intro hε
  have hradius :
      f ε ∈ ((T'.parameterFiber η).radiusQuery (f ∘ x)).scalars ↔
        η ∈ ((T.boxIncidence x ε).mapParameters f).scalars := by
    rw [mapParameters_boxIncidence, mem_radiusQuery_iff, mem_boxIncidence_iff]
  rw [hradius, mem_parameterScalars_iff_small hK hL f hf hη hηsmall]
  simp only [mem_boxIncidence_iff, hε, true_and]

omit [IsRealClosed K] in
/-- The closure at parameter zero is closed under approximation by old points. -/
theorem boxClosure_positiveFamilyClosure_subset {n : ℕ}
    (T : PolynomiallyDefinableSet K (n + 1)) :
    boxClosure (positiveFamilyClosure T) ⊆ positiveFamilyClosure T := by
  intro x hx ε hε δ hδ
  obtain ⟨y, hy, hxy⟩ := hx (ε / 2) (half_pos hε)
  obtain ⟨t, ht, z, hz, hyz⟩ := hy (ε / 2) (half_pos hε) δ hδ
  refine ⟨t, ht, z, hz, fun i => ?_⟩
  calc
    |z i - x i| = |(z i - y i) + (y i - x i)| := by rw [sub_add_sub_cancel]
    _ ≤ |z i - y i| + |y i - x i| := abs_add_le _ _
    _ < ε := by linarith [hyz i, hxy i]

end RealAlgebraicSets
