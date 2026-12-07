import SchubertSandwich.CompactIncidence.UnitaryHaar

/-! # Normalized invariant target measures

The compact unitary group carries its unique invariant probability measure. The two-target
measure is its product with itself.
-/

namespace CompactIncidence

open MeasureTheory

/-- The unitary Haar normalization, two-sided invariance, uniqueness and target product. -/
theorem unitaryHaar_spec :
  ∀ n : ℕ, 2 ≤ n →
    IsProbabilityMeasure (CompactIncidence.unitaryHaar n) ∧
    Measure.IsMulLeftInvariant (CompactIncidence.unitaryHaar n) ∧
    Measure.IsMulRightInvariant (CompactIncidence.unitaryHaar n) ∧
    (∀ μ : Measure (Matrix.unitaryGroup (Fin n) ℂ),
      IsProbabilityMeasure μ → Measure.IsMulLeftInvariant μ → Measure.IsMulRightInvariant μ →
        μ = CompactIncidence.unitaryHaar n) ∧
    unitaryPairHaar n = (CompactIncidence.unitaryHaar n).prod (CompactIncidence.unitaryHaar n) := by
  intro n _
  refine ⟨inferInstance, inferInstance, inferInstance, ?_, rfl⟩
  intro μ hprob hleft _
  exact @unitaryHaar_unique n μ hprob hleft

end CompactIncidence
