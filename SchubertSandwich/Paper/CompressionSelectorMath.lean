import SchubertSandwich.Paper.CompressionSelectorData

/-! # Exact properties of the bounded row selector

A qualifying narrow-case row is selected at the least possible index. The chosen sign
turns its action into its absolute value; rejected and wide cases retain the false sign.
-/

namespace Sandwich

open Complexity LinearProgramming

attribute [local irreducible] inputRank inputDimension rawCoefficientMatrix rawCoefficientValue
  rawTargetNumerator compressionSelectorAction compressionSelectorCutoff

/-- The tag always belongs to the three prescribed cases. -/
theorem compressionSelectorTag_le_two (z : List Bool) : compressionSelectorTag z ≤ 2 := by
  classical
  unfold compressionSelectorTag compressionSlabCase
  dsimp only
  split_ifs <;> omega

/-- A bad case uses exactly row zero. -/
theorem compressionSelectorRow_of_bad (z : List Bool) (htag : compressionSelectorTag z = 0) :
    compressionSelectorRow z = 0 := by
  unfold compressionSelectorRow
  rw [ite_eq_left htag]

/-- A wide good case uses exactly the first largest inverse-row sum. -/
theorem compressionSelectorRow_of_large (z : List Bool) (htag : compressionSelectorTag z = 2) :
    compressionSelectorRow z = argmaxIdx
      (safeInverseRowSum (rawCoefficientMatrix z) (coordinateDimension (inputRank (verifierData z)))
        (predicateDenominator (inputRank (verifierData z)) (inputAccuracy (verifierData z))))
      (coordinateDimension (inputRank (verifierData z))) := by
  unfold compressionSelectorRow
  rw [ite_eq_right (by omega : compressionSelectorTag z ≠ 0), ite_eq_left htag]

/-- The narrow good case uses the first index reaching the exact cleared cutoff. -/
theorem compressionSelectorRow_of_small (z : List Bool) (htag : compressionSelectorTag z = 1) :
    compressionSelectorRow z = firstIdx
      (fun i => compressionSelectorCutoff z ≤ |compressionSelectorAction z i|)
      (coordinateDimension (inputRank (verifierData z))) := by
  unfold compressionSelectorRow
  rw [ite_eq_right (by omega : compressionSelectorTag z ≠ 0),
    ite_eq_right (by omega : compressionSelectorTag z ≠ 2)]

/-- An existing qualifying narrow row ensures that the selected row is in range and qualifies. -/
theorem compressionSelectorRow_small_spec (z : List Bool) (htag : compressionSelectorTag z = 1)
    (hex : ∃ i < coordinateDimension (inputRank (verifierData z)),
      compressionSelectorCutoff z ≤ |compressionSelectorAction z i|) :
    compressionSelectorRow z < coordinateDimension (inputRank (verifierData z)) ∧
      compressionSelectorCutoff z ≤ |compressionSelectorAction z (compressionSelectorRow z)| := by
  rw [compressionSelectorRow_of_small z htag]
  have hi := firstIdx_lt_iff.mpr hex
  exact ⟨hi, firstIdx_spec hi⟩

/-- The selected narrow sign makes the inverse action equal to its absolute value. -/
theorem compressionSelector_signed_eq_abs (z : List Bool) (htag : compressionSelectorTag z = 1) :
    (if compressionSelectorNegative z then
      -compressionSelectorAction z (compressionSelectorRow z)
    else compressionSelectorAction z (compressionSelectorRow z)) =
      |compressionSelectorAction z (compressionSelectorRow z)| := by
  classical
  unfold compressionSelectorNegative
  by_cases hneg : compressionSelectorAction z (compressionSelectorRow z) < 0
  · simp only [htag, true_and, hneg, decide_true, ite_true, abs_of_neg hneg]
  · simp only [htag, true_and, hneg, decide_false, Bool.false_eq_true, ite_false,
      abs_of_nonneg (le_of_not_gt hneg)]

/-- Both cases that do not use a signed cutoff have the false sign. -/
theorem compressionSelectorNegative_of_not_small (z : List Bool)
    (htag : compressionSelectorTag z ≠ 1) : compressionSelectorNegative z = false := by
  classical
  simp only [compressionSelectorNegative, htag, false_and, decide_false]

end Sandwich
