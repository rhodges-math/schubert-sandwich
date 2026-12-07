import SchubertSandwich.Paper.CompressionParameters
import SchubertSandwich.Paper.ParameterFP

/-! # Polynomial-time description field lengths

All permutation, witness, selector and offset widths are computed in unary from rank
and precision. The target coordinates themselves remain fixed-width binary words.
-/

namespace Sandwich

open Complexity Encodings

/-- The field width of each nonpivot displacement is polynomial-time in unary. -/
theorem ordinaryOffsetBits_unary {N P : List Bool → ℕ} (hN : UnaryFn N) (hP : UnaryFn P) :
    UnaryFn fun z => ordinaryOffsetBits (N z) (P z) :=
  ((UnaryFn.const 2).mul hP).add (compressionOverhead_unary hN)

/-- The field width of the pivot displacement is polynomial-time in unary. -/
theorem pivotOffsetBits_unary {N P : List Bool → ℕ} (hN : UnaryFn N) (hP : UnaryFn P) :
    UnaryFn fun z => pivotOffsetBits (N z) (P z) :=
  ((((UnaryFn.const 3).mul hP).add (UnaryFn.const 1)).div (UnaryFn.const 2)).add
    (compressionOverhead_unary hN)

/-- The full description width is polynomial-time in unary. -/
theorem shortSeedBits_unary {N P : List Bool → ℕ} (hN : UnaryFn N) (hP : UnaryFn P) :
    UnaryFn fun z => shortSeedBits (N z) (P z) := by
  have hd := coordinateDimension_unary hN
  exact ((((((permutationFieldBits_unary hN).add (hd.mul hP)).add (slotBits_unary hN)).add
    ((hd.sub (UnaryFn.const 1)).mul (ordinaryOffsetBits_unary hN hP))).add
      (pivotOffsetBits_unary hN hP)).add (natClogTwo_unary hd)).add (UnaryFn.const 1)

end Sandwich
