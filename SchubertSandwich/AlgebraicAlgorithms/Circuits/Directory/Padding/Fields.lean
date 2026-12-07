import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.WidthPadding
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.FixedDimensionDirectory

/-! # Compact fields used to describe a padded family -/

namespace RelativizedClasses

open Complexity Encodings LinearProgramming

/-- The exponent is formed from the short shape summary and stays in binary. -/
def directoryPaddingPower (power : ℕ) (summary : List Bool) : List Bool :=
  (Nat.fromBitsLE summary ^ (power + 1)).bits

/-- Fixed natural powers of a compact binary field are computed in polynomial time. -/
theorem directoryPaddingPower_mem_FP (power : ℕ) : directoryPaddingPower power ∈ FP :=
  (DirectoryNat.read id_mem_FP).pow (power + 1)

/-- The compact shape summary can be computed from the old depth and width fields. -/
theorem LayerDirectory.paddingBase_mem_FP {family : List Bool → LayerSchedule} (h : LayerDirectory
    family) :
    DirectoryNat (directoryPaddingBase family) := by
  have shape : DirectoryNat (fun word : List Bool => word.length) :=
    DirectoryNat.ofUnary (UnaryFn.length id_mem_FP)
  exact (((DirectoryNat.constant 1).add shape).add h.depth.size |>.add h.width.size).add
    (DirectoryNat.constant 1)

/-- A clock containing one unary mark per old address digit, including any needed leading zeros. -/
def directoryOldWidthClock (family : List Bool → LayerSchedule) (shape : List Bool) : List Bool :=
  List.replicate (family shape).width.size true

/-- The width follows this prefix in the standard dimensions code. -/
def directoryDimensionsPrefix (stage : LayerSchedule) : List Bool :=
  delimit stage.literalCount.bits ++ delimit stage.resultCount.bits ++ delimit stage.depth.bits

/-- The dimensions prefix contains only the three compact old count fields. -/
theorem LayerDirectory.dimensionsPrefix_mem_FP {family : List Bool → LayerSchedule}
    (h : LayerDirectory family) : (fun shape => directoryDimensionsPrefix (family shape)) ∈ FP := by
  have delimit_mem {f : List Bool → List Bool} (compute : f ∈ FP) :
      (fun word => delimit (f word)) ∈ FP := by
    simpa only [pair, List.append_nil] using mem_FP_pair compute (constFn_mem_FP [])
  exact Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (delimit_mem h.literalCount) (delimit_mem h.resultCount))
      (delimit_mem h.depth)

/-- Joining the prefix and the final width word gives the exact padded dimensions. -/
theorem directoryPaddedDimensions_eq (family : List Bool → LayerSchedule)
    (power : ℕ) (shape : List Bool) :
    (directoryPaddedSchedule family power shape).circuit.dimensions =
      directoryDimensionsPrefix (family shape) ++
        List.replicate (directoryPaddingBase family shape ^ (power + 1)) false ++ [true] := by
  have width : (directoryPaddedWidth family power shape).bits =
      List.replicate (directoryPaddingBase family shape ^ (power + 1)) false ++ [true] := by
    unfold directoryPaddedWidth
    simpa using bits_mul_radix 1 (directoryPaddingBase family shape ^ (power + 1)) (by decide)
  simp only [ParallelBitCircuit.dimensions, pair, directoryDimensionsPrefix, width,
    List.append_assoc]

end RelativizedClasses
