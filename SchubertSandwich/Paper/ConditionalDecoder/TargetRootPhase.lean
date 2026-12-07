import SchubertSandwich.Paper.ConditionalDecoder.TargetMachineGraph
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.DirectoryNatArithmetic
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision
import SchubertSandwich.Paper.ConditionalDecoder.TargetMachinePivot
import SchubertSandwich.Paper.ConditionalDecoder.RecordDegreeWords
import SchubertSandwich.Paper.ConditionalDecoder.RoundingPairWords
import SchubertSandwich.Encodings.BitstringListRead
import SchubertSandwich.Paper.ConditionalDecoder.RecordWalkVerified
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordWords
import Complexitylib.Classes.P.Cobham.Internal.Reverse
import SchubertSandwich.Paper.ConditionalDecoder.EndpointCoefficientReader
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.IndexedPhaseStart
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PrefixSignWords
import SchubertSandwich.Paper.ConditionalDecoder.EndpointRootPhase

/-! # The indexed root machine and rounding pair use the saved endpoint record -/

noncomputable section

namespace Sandwich

attribute [local irreducible] chartPacketDifferential targetMachineChartSource

open Complexity Encodings PolynomialSystems RelativizedClasses

/-- The Neff bound uses the binary widths of its numerical parameters. -/
def targetRootAllowance (degree width precision constant power : ℕ) : ℕ :=
  constant * (1 + degree.size + width.size + precision.size) ^ power

/-- The root workspace is a unary polynomial in the short request. -/
theorem targetRootAllowance_unary {D W P : List Bool → List Bool}
    (hd : D ∈ FP) (hw : W ∈ FP) (hp : P ∈ FP) (constant power : ℕ) :
    UnaryFn (fun x => targetRootAllowance (Nat.fromBitsLE (D x)) (Nat.fromBitsLE (W x))
      (Nat.fromBitsLE (P x)) constant power) := by
  have size {A : List Bool → List Bool} (h : A ∈ FP) :
      UnaryFn (fun x => (Nat.fromBitsLE (A x)).size) := by
    have normal := binaryAddressAdd_mem_FP h (constFn_mem_FP [])
    simpa only [← Nat.size_eq_bits_len, show Nat.fromBitsLE [] = 0 from rfl, Nat.add_zero] using
      UnaryFn.length normal
  have total := (((UnaryFn.const 1).add (size hd)).add (size hw)).add (size hp)
  exact (UnaryFn.const constant).mul (total.pow_const power)

end Sandwich
