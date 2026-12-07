import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Padded.Setup
import Mathlib.Data.Finset.Lattice.Fold

/-! # Choose the padding exponent from the compact callback resource bounds -/

namespace RelativizedClasses

open Complexity

/-- The padded circuit's own binary address measure. -/
abbrev paddedDirectorySpace (family : List Bool → LayerSchedule) (power : ℕ) (shape : List Bool) :=
  (directoryPaddedSchedule family power shape).circuit.addressSpace shape.length

/-- The enlarged width has enough bits to absorb the old polynomial directory's space. -/
theorem directoryPaddingPower_le_space (family : List Bool → LayerSchedule) (power : ℕ)
    (shape : List Bool) :
    directoryPaddingBase family shape ^ (power + 1) + 1 ≤ paddedDirectorySpace family power
      shape := by
  let G := directoryPaddingBase family shape ^ (power + 1)
  have binary : (2 ^ G : ℕ).bits = List.replicate G false ++ [true] := by
    simpa using bits_mul_radix 1 G (by decide)
  have size : (2 ^ G : ℕ).size = G + 1 := by
    rw [← Nat.size_eq_bits_len, binary, List.length_append, List.length_replicate,
      List.length_singleton]
  unfold paddedDirectorySpace ParallelBitCircuit.addressSpace
  change G + 1 ≤ 1 + shape.length + (family shape).depth.size + (2 ^ G : ℕ).size
  rw [size]
  omega

/-- The old canonical counts make a short prefix; the padded width is appended separately. -/
theorem directoryDimensionsPrefix_length (family : List Bool → LayerSchedule) (shape : List Bool) :
    (directoryDimensionsPrefix (family shape)).length ≤ 6 * directoryPaddingBase family shape := by
  have delimitLength (w : List Bool) : (delimit w).length = 2 * w.length + 2 := by
    simpa only [pair, List.append_nil, List.length_nil, Nat.add_zero] using pair_length w []
  let s := family shape
  have literalSize : s.literalCount.size ≤ s.width.size := Nat.size_le_size s.literalCount_le
  have resultSize : s.resultCount.size ≤ s.width.size := Nat.size_le_size s.resultCount_le
  unfold directoryDimensionsPrefix directoryPaddingBase ParallelBitCircuit.addressSpace
  simp only [List.length_append, delimitLength, Nat.size_eq_bits_len]
  change 2 * s.literalCount.size + 2 + (2 * s.resultCount.size + 2) + (2 * s.depth.size + 2) ≤
    6 * (1 + shape.length + s.depth.size + s.width.size + 1)
  omega

namespace PaddedDirectoryMachines

variable {family : List Bool → LayerSchedule} {h : LayerDirectory family} {power : ℕ}

/-- A common workspace cap covers both branch types and every valid address of the padded family. -/
structure Budget (m : PaddedDirectoryMachines h power) (shape : List Bool) (cap : ℕ) : Prop where
  /-- The common compact shape writers read the genuine shape packet. -/
  fieldTime : ∀ i, (paddedDirectoryField h i).cost shape cap
  /-- The one large dimensions clock expands only the final width. -/
  exponent : (paddedDirectoryExponentField power).cost (directoryPaddingBase family shape).bits cap
  /-- The entire emitted dimensions packet fits the linear result window. -/
  dimensions : (directoryDimensionsPrefix (family shape)).length +
    directoryPaddingBase family shape ^ (power + 1) + 3 ≤ cap
  /-- Setup is linear in the possibly widened raw request. -/
  parser : 192 * paddedDirectorySpace family power shape ≤ cap
  /-- The range flags are linear in their own possibly widened histories. -/
  flagTime : ∀ n ≤ paddedDirectorySpace family power shape,
    1 + m.gate.flag.timeBound.eval n ≤ cap
  /-- Only compact addresses ever feed the original descriptor. -/
  originalTime : ∀ n ≤ 4 * directoryPaddingBase family shape,
    n + 2 ≤ cap ∧ 1 + m.gate.original.timeBound.eval n ≤ cap

end PaddedDirectoryMachines

end RelativizedClasses
