import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddressRead
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision

/-! # Decode a literal query with binary quotients and remainders -/

namespace PolynomialSystems

open Complexity RelativizedClasses

/-- The three addressed source fields each have a fixed tag. -/
def qeLiteralAddressCode : Option RealQELiteralAddress → List Bool
  | none => [false]
  | some (.relation atom bit) => [true, false, false] ++ pair atom.bits bit.bits
  | some (.coefficient atom slot bit) => [true, true, false] ++ pair atom.bits (pair slot.bits
      bit.bits)
  | some (.booleanNode node bit) => [true, false, true] ++ pair node.bits bit.bits

/-- Number and stride fields are binary. Addressing does not enumerate any coefficient slots. -/
theorem qeLiteralAddressCode_mem_FP {Shape : List Bool → RealQEShape}
    {A : List Bool → List Bool} (ha : A ∈ FP)
    (hDense : (fun x => (Shape x).denseLength.bits) ∈ FP)
    (hTotal : (fun x => (Shape x).literalLength.bits) ∈ FP)
    (hAtom : (fun x => (Shape x).atomStride.bits) ∈ FP)
    (hCoeff : (fun x => (Shape x).coefficientStride.bits) ∈ FP)
    (hNode : (fun x => (Shape x).nodeStride.bits) ∈ FP) :
    (fun x => qeLiteralAddressCode ((Shape x).literalAddress (Nat.fromBitsLE (A x)))) ∈ FP := by
  let atom x := Nat.fromBitsLE (A x) / (Shape x).atomStride
  let offset x := Nat.fromBitsLE (A x) % (Shape x).atomStride
  let denseLimit x := (Shape x).denseLength
  let totalLimit x := (Shape x).literalLength
  let nodeOffset x := Nat.fromBitsLE (A x) - denseLimit x
  have hden : FPPred (fun x => Nat.fromBitsLE (A x) < denseLimit x) :=
    (binaryAddressLt_fpPred ha hDense).of_iff (fun _ => by simp only [denseLimit,
      Nat.fromBitsLE_bits])
  have htot : FPPred (fun x => Nat.fromBitsLE (A x) < totalLimit x) :=
    (binaryAddressLt_fpPred ha hTotal).of_iff (fun _ => by simp only [totalLimit,
      Nat.fromBitsLE_bits])
  have hatom : (fun x => (atom x).bits) ∈ FP := by
    refine mem_FP_of_eq (binaryAddressDiv_mem_FP ha hAtom) fun x => ?_
    simp only [atom, Nat.fromBitsLE_bits]
  have hoff : (fun x => (offset x).bits) ∈ FP := by
    refine mem_FP_of_eq (binaryAddressMod_mem_FP ha hAtom) fun x => ?_
    simp only [offset, Nat.fromBitsLE_bits]
  have hoff3 : (fun x => (offset x - 3).bits) ∈ FP := by
    refine mem_FP_of_eq (binaryAddressSub_mem_FP hoff (constFn_mem_FP (3 : ℕ).bits)) fun _ => ?_
    simp only [Nat.fromBitsLE_bits]
  have hnodeOff : (fun x => (nodeOffset x).bits) ∈ FP := by
    refine mem_FP_of_eq (binaryAddressSub_mem_FP ha hDense) fun _ => ?_
    simp only [nodeOffset, denseLimit, Nat.fromBitsLE_bits]
  have hrel := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false, false]) (mem_FP_pair hatom hoff)
  have hcoeff := Cobham.appendFn_mem_FP (constFn_mem_FP [true, true, false])
    (mem_FP_pair hatom (mem_FP_pair (binaryAddressDiv_mem_FP hoff3 hCoeff)
      (binaryAddressMod_mem_FP hoff3 hCoeff)))
  have hsyntax := Cobham.appendFn_mem_FP (constFn_mem_FP [true, false, true])
    (mem_FP_pair (binaryAddressDiv_mem_FP hnodeOff hNode) (binaryAddressMod_mem_FP hnodeOff hNode))
  have relationTag : FPPred (fun x => offset x < 3) :=
    (binaryAddressLt_fpPred hoff (constFn_mem_FP (3 : ℕ).bits)).of_iff fun _ => by
      simp only [Nat.fromBitsLE_bits]
  refine mem_FP_of_eq (FPPred.ite_mem_FP hden (FPPred.ite_mem_FP relationTag hrel hcoeff)
    (FPPred.ite_mem_FP htot hsyntax (constFn_mem_FP [false]))) fun x => ?_
  unfold RealQEShape.literalAddress
  dsimp only [denseLimit, totalLimit, atom, offset, nodeOffset]
  simp only [Nat.fromBitsLE_bits]
  split <;> split <;> rfl

end PolynomialSystems
