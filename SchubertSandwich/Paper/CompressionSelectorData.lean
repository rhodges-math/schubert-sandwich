import SchubertSandwich.Paper.CompressionSlabFP
import SchubertSandwich.Paper.RawSlabFP
import SchubertSandwich.Paper.RawCoefficientData

/-! # Deterministic discrepancy row and sign on the original verifier wire

Bad cubes use row zero. The wide good case uses the first maximal inverse row sum. The
narrow good case scans for the first inverse action reaching the cleared inner cutoff.
-/

noncomputable section

namespace Sandwich

open Complexity LinearProgramming

/-- The original wire's exact bad/small/large case tag. -/
def compressionSelectorTag (z : List Bool) : ℕ :=
  let n := inputRank (verifierData z)
  let s := inputAccuracy (verifierData z)
  compressionSlabCase (rawCoefficientMatrix z) (coordinateDimension n)
    (predicateDenominator n s) (predicateRadiusNum n s) (predicateGoodNum n s)

/-- The exact integer inverse-row action on the target-minus-value numerator vector. -/
def compressionSelectorAction (z : List Bool) (i : ℕ) : ℤ :=
  let n := inputRank (verifierData z)
  let s := inputAccuracy (verifierData z)
  safeInverseMulVecNum (rawCoefficientMatrix z) (coordinateDimension n)
    (predicateDenominator n s) (fun j => rawTargetNumerator z j - rawCoefficientValue z j) i

/-- The cleared strict-inner cutoff used by the narrow-case row scan. -/
def compressionSelectorCutoff (z : List Bool) : ℤ :=
  let n := inputRank (verifierData z)
  let s := inputAccuracy (verifierData z)
  compressionSlabLower (rawCoefficientMatrix z) (coordinateDimension n)
    (predicateDenominator n s) (predicateRadiusNum n s) (predicateErrorNum n s) 1

/-- The total bounded row selector, using the dimension as sentinel if no narrow row qualifies. -/
def compressionSelectorRow (z : List Bool) : ℕ :=
  let n := inputRank (verifierData z)
  let s := inputAccuracy (verifierData z)
  let d := coordinateDimension n
  let D : ℤ := predicateDenominator n s
  if compressionSelectorTag z = 0 then 0 else
    if compressionSelectorTag z = 2 then
      argmaxIdx (safeInverseRowSum (rawCoefficientMatrix z) d D) d
    else firstIdx (fun i => compressionSelectorCutoff z ≤ |compressionSelectorAction z i|) d

/-- Only the narrow case selects a sign, with negativity turning the chosen action positive. -/
def compressionSelectorNegative (z : List Bool) : Bool := by
  classical
  exact decide (compressionSelectorTag z = 1 ∧
    compressionSelectorAction z (compressionSelectorRow z) < 0)

end Sandwich
