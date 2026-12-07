import SchubertSandwich.CompactIncidence.UnitaryTargets

/-! # Normalized Haar measures on unitary targets

The whole compact group is the normalizing compact set. Its Haar measure is a probability
measure, invariant on both sides. The target pair carries the product of these measures.
-/

noncomputable section

namespace CompactIncidence

open MeasureTheory MeasureTheory.Measure Set

private def unitaryHaarSet (n : ℕ) : TopologicalSpace.PositiveCompacts
    (Matrix.unitaryGroup (Fin n) ℂ) :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

/-- Haar measure on the unitary group, normalized to total mass one. -/
def unitaryHaar (n : ℕ) : Measure (Matrix.unitaryGroup (Fin n) ℂ) :=
  haarMeasure (unitaryHaarSet n)

/-- The normalized unitary Haar measure is a probability measure. -/
instance unitaryHaar_probability (n : ℕ) : IsProbabilityMeasure (unitaryHaar n) where
  measure_univ := haarMeasure_self

/-- Normalized Haar measure is invariant under multiplication on the left. -/
instance unitaryHaar_leftInvariant (n : ℕ) : IsMulLeftInvariant (unitaryHaar n) := by
  unfold unitaryHaar
  infer_instance

/-- Right translations preserve normalized Haar measure on the compact unitary group. -/
instance unitaryHaar_rightInvariant (n : ℕ) : IsMulRightInvariant (unitaryHaar n) where
  map_mul_right_eq_self g := by
    symm
    apply (haarMeasure_eq_iff (unitaryHaarSet n)
      (Measure.map (fun U => U * g) (unitaryHaar n))).mpr
    change Measure.map (fun U => U * g) (unitaryHaar n) univ = 1
    exact measure_univ

/-- The probability normalization uniquely determines the invariant unitary measure. -/
theorem unitaryHaar_unique (n : ℕ) (μ : Measure (Matrix.unitaryGroup (Fin n) ℂ))
    [IsProbabilityMeasure μ] [IsMulLeftInvariant μ] : μ = unitaryHaar n := by
  rw [haarMeasure_unique μ (unitaryHaarSet n)]
  change μ univ • haarMeasure (unitaryHaarSet n) = unitaryHaar n
  rw [measure_univ, one_smul]
  rfl

/-- The unitary-pair target uses the product of the two normalized Haar measures. -/
def unitaryPairHaar (n : ℕ) : Measure (UnitaryPair n) :=
  (unitaryHaar n).prod (unitaryHaar n)

/-- The product target measure is normalized to total mass one. -/
instance unitaryPairHaar_probability (n : ℕ) : IsProbabilityMeasure (unitaryPairHaar n) := by
  unfold unitaryPairHaar
  infer_instance

/-- The target probability measure is invariant under multiplication on the left. -/
instance unitaryPairHaar_leftInvariant (n : ℕ) : IsMulLeftInvariant (unitaryPairHaar n) := by
  unfold unitaryPairHaar
  infer_instance

/-- The target probability measure is invariant under multiplication on the right. -/
instance unitaryPairHaar_rightInvariant (n : ℕ) : IsMulRightInvariant (unitaryPairHaar n) := by
  unfold unitaryPairHaar
  infer_instance

end CompactIncidence
