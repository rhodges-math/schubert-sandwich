import SchubertSandwich.Paper.ConditionalDecoder.SlabAtomAddress
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision
import SchubertSandwich.Paper.ConditionalDecoder.SlabShortCoefficientWords

/-! # Polynomial-time packed field decoding for slab atoms -/

namespace Sandwich

open Complexity RelativizedClasses

/-- An atom's three-bit tag is followed by the fields its one coefficient needs. -/
def SlabAtomAddress.code : SlabAtomAddress → List Bool
  | .gate i => [false, false, false] ++ i.bits
  | .maximum i sign => [true, false, false, sign] ++ i.bits
  | .offPivot i => [false, true, false] ++ i.bits
  | .box i upper => [true, true, false, upper] ++ i.bits
  | .derivative i upper => [false, false, true, upper] ++ i.bits
  | .bin i j => [true, false, true] ++ pair i.bits j.bits
  | .endpoint => [false, true, true]

private theorem slabAtomAddress_tagWord (tag : List Bool) {B : List Bool → List Bool}
    (h : B ∈ FP) : (fun x => tag ++ B x) ∈ FP := Cobham.appendFn_mem_FP (constFn_mem_FP tag) h

private theorem boolHalfIndex_mem_FP {J : List Bool → List Bool} (hj : J ∈ FP) (tag : List Bool) :
    (fun x => tag ++ (decide (Nat.fromBitsLE (J x) % 2 = 1) ::
      (Nat.fromBitsLE (J x) / 2).bits)) ∈ FP := by
  let two := constFn_mem_FP (2 : ℕ).bits
  let one := constFn_mem_FP (1 : ℕ).bits
  have hmod := binaryAddressMod_mem_FP hj two
  have hsign := selectSlabTerm_mem_FP hmod one (constFn_mem_FP [true]) (constFn_mem_FP [false])
  refine mem_FP_of_eq
    (slabAtomAddress_tagWord tag (Cobham.appendFn_mem_FP hsign (binaryAddressDiv_mem_FP hj two)))
    fun x => ?_
  simp only [Nat.fromBitsLE_bits]
  split <;> rename_i h <;> simp [h]

/-- All atom tags and fields can be recovered by binary arithmetic on the short shape counts. -/
theorem slabAtomAddressCode_mem_FP {F G D A : List Bool → List Bool}
    (hf : F ∈ FP) (hg : G ∈ FP) (hd : D ∈ FP) (ha : A ∈ FP) :
    (fun x => (slabAtomAddress (Nat.fromBitsLE (F x)) (Nat.fromBitsLE (G x))
      (Nat.fromBitsLE (D x)) (Nat.fromBitsLE (A x))).code) ∈ FP := by
  let one := constFn_mem_FP (1 : ℕ).bits
  let two := constFn_mem_FP (2 : ℕ).bits
  let three := constFn_mem_FP (3 : ℕ).bits
  have heq := binaryAddressAdd_mem_FP hg (binaryAddressAdd_mem_FP one hd)
  have hrank := binaryAddressMul_mem_FP hd two
  have hAlternatives := binaryAddressMul_mem_FP hrank heq
  have hSigned := binaryAddressLt_fpPred ha hAlternatives
  have hPos := binaryAddressMod_mem_FP ha heq
  have hChoice := binaryAddressDiv_mem_FP ha heq
  have hgate := slabAtomAddress_tagWord [false, false, false] hPos
  have hmax := boolHalfIndex_mem_FP hChoice [true, false, false]
  have hoff := slabAtomAddress_tagWord [false, true, false]
    (binaryAddressSub_mem_FP hPos (binaryAddressAdd_mem_FP hg one))
  have heqs := FPPred.ite_mem_FP (binaryAddressLt_fpPred hPos hg) hgate
    (selectSlabTerm_mem_FP hPos hg hmax hoff)
  have hp := binaryAddressSub_mem_FP ha hAlternatives
  have hf₂ := binaryAddressMul_mem_FP hf two
  have hf₄ := binaryAddressAdd_mem_FP hf₂ hf₂
  have hWeak := binaryAddressAdd_mem_FP hf₂ (binaryAddressAdd_mem_FP hf₂ (binaryAddressMul_mem_FP
    hd three))
  have hbox := boolHalfIndex_mem_FP hp [true, true, false]
  have hrow := boolHalfIndex_mem_FP (binaryAddressSub_mem_FP hp hf₂) [false, false, true]
  have hbinPos := binaryAddressSub_mem_FP hp hf₄
  have hbin := slabAtomAddress_tagWord [true, false, true]
    (mem_FP_pair (binaryAddressDiv_mem_FP hbinPos three) (binaryAddressMod_mem_FP hbinPos three))
  have hshared := FPPred.ite_mem_FP (binaryAddressLt_fpPred hp hf₂) hbox
    (FPPred.ite_mem_FP (binaryAddressLt_fpPred hp hf₄) hrow
      (FPPred.ite_mem_FP (binaryAddressLt_fpPred hp hWeak) hbin (constFn_mem_FP [false,
        true, true])))
  refine mem_FP_of_eq (FPPred.ite_mem_FP hSigned heqs hshared) fun x => ?_
  unfold slabAtomAddress sharedSlabAtomAddress
  simp only [Nat.fromBitsLE_bits]
  split
  · split <;> [rfl; skip]
    split <;> rfl
  · split <;> [rfl; skip]
    split <;> [rfl; skip]
    split <;> rfl

end Sandwich
