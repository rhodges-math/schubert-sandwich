import SchubertSandwich.Paper.ConditionalDecoder.QEShapeStrideWords
import Complexitylib.Classes.P.NatCodes
import SchubertSandwich.PolynomialSystems.DecoderEncoding.FixedBits

/-! # Write a one-block elimination header from compact fields -/

namespace PolynomialSystems

open Complexity RelativizedClasses Encodings LinearProgramming

local notation "natField" => PolynomialSystems.naturalField
local notation "bitsOf" => PolynomialSystems.fixedNatBits

/-- A natural field stores the width of its own binary word with one digit allowed for zero. -/
theorem qeNaturalField_mem_FP {V : List Bool → List Bool} (hv : V ∈ FP) :
    (fun z => natField (Nat.fromBitsLE (V z))) ∈ FP := by
  let n x := Nat.fromBitsLE (V x)
  let width x := max 1 (n x).size
  have hb : (fun x => (n x).bits) ∈ FP := by
    simpa only [n, LinearProgramming.binValLE_eq_fromBitsLE] using binaryValue_bits_mem_FP hv
  have hw : UnaryFn width := ((UnaryFn.const 1).max (UnaryFn.length hb)).of_eq fun x => by
    simp only [width, Nat.size_eq_bits_len]
  have hcode := Cobham.appendFn_mem_FP hw.mem_FP (mem_FP_comp (fitTo_mem_FP hw hb)
    (Cobham.cons_mem_FP false))
  refine mem_FP_of_eq hcode fun z => ?_
  have hlen : (n z).bits.length ≤ width z := by
    change (n z).bits.length ≤ max 1 (n z).size
    rw [Nat.size_eq_bits_len]
    exact Nat.le_max_right _ _
  have hfit := fitTo_unsigned_word (width z) (n z).bits hlen
  rw [LinearProgramming.binValLE_eq_fromBitsLE, Nat.fromBitsLE_bits, word_natCast] at hfit
  change List.replicate (width z) true ++ false :: fitTo (width z) (n z).bits = natField (n z)
  rw [hfit]
  change _ = List.replicate ((n z).log2 + 1) true ++ false ::
    bitsOf ((n z).log2 + 1) (n z)
  rw [qeFixedBits_toBitsLE, qeBinaryWidth_eq]

/-- The literal generator writes just one existential block and the four short shape fields. -/
theorem qeOneExistsShapeWire_mem_FP {V A D W F : List Bool → List Bool}
    (hv : V ∈ FP) (ha : A ∈ FP) (hd : D ∈ FP) (hw : W ∈ FP) (hf : F ∈ FP) :
    (fun z => (RealQEShape.mk [(.exists', Nat.fromBitsLE (V z))] (Nat.fromBitsLE (A z))
      (Nat.fromBitsLE (D z)) (Nat.fromBitsLE (W z)) (Nat.fromBitsLE (F z))).wire) ∈ FP := by
  have hstart := constFn_mem_FP (natField 1 ++ [false])
  have hvars := qeNaturalField_mem_FP hv
  have hatoms := qeNaturalField_mem_FP ha
  have hdeg := qeNaturalField_mem_FP hd
  have hwidth := qeNaturalField_mem_FP hw
  have hformula := qeNaturalField_mem_FP hf
  refine mem_FP_of_eq
    (Cobham.appendFn_mem_FP hstart (Cobham.appendFn_mem_FP hvars (Cobham.appendFn_mem_FP hatoms
      (Cobham.appendFn_mem_FP hdeg (Cobham.appendFn_mem_FP hwidth hformula))))) fun z => ?_
  simp [RealQEShape.wire, List.append_assoc]
  rfl

end PolynomialSystems

