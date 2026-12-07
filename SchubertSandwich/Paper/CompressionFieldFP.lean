import SchubertSandwich.Paper.CompressionFields
import SchubertSandwich.Paper.CompressionLengthFP
import SchubertSandwich.Encodings.FixedFieldFP

/-! # Polynomial-time operations on short seed fields

The cube and selector are slices at unary lengths. Offset values remain in fixed-width
binary words. The row value is read with a unary cap, so oversized selectors stay bounded.
-/

namespace Sandwich

open Complexity Encodings LinearProgramming

variable {N P : List Bool → ℕ} {C : List Bool → List Bool}

/-- Skipping the permutation header is polynomial-time. -/
theorem shortSeedAfterPermutations_mem_FP (hN : UnaryFn N) (hC : C ∈ FP) :
    (fun z => shortSeedAfterPermutations (N z) (C z)) ∈ FP :=
  drop_mem_FP hC (permutationFieldBits_unary hN)

/-- The complete cube-and-slot witness is a polynomial-time slice. -/
theorem shortSeedWitness_mem_FP (hN : UnaryFn N) (hP : UnaryFn P) (hC : C ∈ FP) :
    (fun z => shortSeedWitness (N z) (P z) (C z)) ∈ FP :=
  take_mem_FP (shortSeedAfterPermutations_mem_FP hN hC)
    (((coordinateDimension_unary hN).mul hP).add (slotBits_unary hN))

/-- The cube prefix of a short code is a polynomial-time slice. -/
theorem shortSeedCube_mem_FP (hN : UnaryFn N) (hP : UnaryFn P) (hC : C ∈ FP) :
    (fun z => shortSeedCube (N z) (P z) (C z)) ∈ FP :=
  take_mem_FP (shortSeedAfterPermutations_mem_FP hN hC)
    ((coordinateDimension_unary hN).mul hP)

private theorem shortSeedSelectors_mem_FP (hN : UnaryFn N) (hP : UnaryFn P) (hC : C ∈ FP) :
    (fun z => shortSeedSelectors (N z) (P z) (C z)) ∈ FP :=
  drop_mem_FP (shortSeedAfterPermutations_mem_FP hN hC)
    (((coordinateDimension_unary hN).mul hP).add (slotBits_unary hN))

private theorem shortSeedAfterSign_mem_FP (hN : UnaryFn N) (hP : UnaryFn P) (hC : C ∈ FP) :
    (fun z => shortSeedAfterSign (N z) (P z) (C z)) ∈ FP :=
  drop_mem_FP (shortSeedSelectors_mem_FP hN hP hC) (UnaryFn.const 1)

private theorem shortSeedOffsets_mem_FP (hN : UnaryFn N) (hP : UnaryFn P) (hC : C ∈ FP) :
    (fun z => shortSeedOffsets (N z) (P z) (C z)) ∈ FP :=
  drop_mem_FP (shortSeedAfterSign_mem_FP hN hP hC) (natClogTwo_unary (coordinateDimension_unary hN))

/-- The row selector, clipped to the first out-of-range value, is computable in unary. -/
theorem shortSeedRow_clipped_unary (hN : UnaryFn N) (hP : UnaryFn P) (hC : C ∈ FP) :
    UnaryFn fun z => min (shortSeedRow (N z) (P z) (C z)) (coordinateDimension (N z)) := by
  have hd := coordinateDimension_unary hN
  have hf := blockOf_mem_FP (natClogTwo_unary hd) (shortSeedAfterSign_mem_FP hN hP hC)
    (UnaryFn.const 0)
  simpa only [shortSeedRow, fixedFieldValue, LinearProgramming.binValLE_eq_fromBitsLE] using
    (UnaryFn.fromBitsLE_min hf hd)

/-- The sign selector is polynomial-time as one Boolean bit. -/
theorem shortSeedSign_mem_FP (hN : UnaryFn N) (hP : UnaryFn P) (hC : C ∈ FP) :
    (fun z => [shortSeedSign (N z) (P z) (C z)]) ∈ FP := by
  refine mem_FP_of_eq (getBit_mem_FP (shortSeedSelectors_mem_FP hN hP hC)
    (UnaryFn.const 0)) fun z => ?_
  unfold shortSeedSign
  cases shortSeedSelectors (N z) (P z) (C z) <;> rfl

/-- A nonpivot offset is computed in any adequate binary working width. -/
theorem shortSeedOrdinary_wordFn {W I : List Bool → ℕ}
    (hN : UnaryFn N) (hP : UnaryFn P) (hC : C ∈ FP)
    (hW : UnaryFn W) (hI : UnaryFn I) (hwidth : ∀ z, ordinaryOffsetBits (N z) (P z) ≤ W z) :
    WordFn W fun z => (shortSeedOrdinary (N z) (P z) (C z) (I z) : ℤ) :=
  fixedFieldValue_wordFn (ordinaryOffsetBits_unary hN hP) hW hI
    (shortSeedOffsets_mem_FP hN hP hC) hwidth

/-- The pivot offset is computed in any adequate binary working width. -/
theorem shortSeedPivot_wordFn {W : List Bool → ℕ}
    (hN : UnaryFn N) (hP : UnaryFn P) (hC : C ∈ FP)
    (hW : UnaryFn W) (hwidth : ∀ z, pivotOffsetBits (N z) (P z) ≤ W z) :
    WordFn W fun z => (shortSeedPivot (N z) (P z) (C z) : ℤ) := by
  have hd := (coordinateDimension_unary hN).sub (UnaryFn.const 1)
  have ho := ordinaryOffsetBits_unary hN hP
  exact fixedFieldValue_wordFn (pivotOffsetBits_unary hN hP) hW (UnaryFn.const 0)
    (drop_mem_FP (shortSeedOffsets_mem_FP hN hP hC) (hd.mul ho)) hwidth

/-- Locating a nonpivot field preserves polynomial-time unary indexing. -/
theorem nonpivotOrdinal_unary {J I : List Bool → ℕ} (hJ : UnaryFn J) (hI : UnaryFn I) :
    UnaryFn fun z => nonpivotOrdinal (J z) (I z) :=
  UnaryFn.ite (FPPred.lt hI hJ) hI (hI.sub (UnaryFn.const 1))

end Sandwich
