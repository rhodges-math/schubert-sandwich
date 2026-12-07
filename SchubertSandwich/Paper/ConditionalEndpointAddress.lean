import SchubertSandwich.Paper.ConditionalEndpointCoefficients
import SchubertSandwich.Paper.ConditionalDecoder.IndexedPrefixAddress

/-! # Binary arithmetic for one midpoint coefficient request -/

namespace Sandwich

open Complexity RelativizedClasses

/-- The compact computation of a one-based oracle address, or no query for a zero bit. -/
def endpointMidpointAddress (total spacing length start position : ℕ) : Option ℕ :=
  let delta := total - position
  let r := delta / spacing
  if delta % spacing = 0 ∧ 0 < r ∧ r ≤ length ∧ r < start then some r else none

/-- The binary arithmetic uses exactly the valid table index in the cleared midpoint. -/
theorem endpointMidpointAddress_eq {d L : ℕ} (b : ℕ) (i : Fin d) (start position : ℕ) :
    endpointMidpointAddress (b * targetRadiusExponent d L) (b * targetCoordinateNumber i)
      L start position =
        (endpointMidpointQuery (L := L) b i start position).map (fun r => r.val + 1) := by
  unfold endpointMidpointAddress endpointMidpointQuery
  dsimp only
  split_ifs with h
  · simp only [Option.map_some, Nat.sub_add_cancel (Nat.succ_le_of_lt h.2.1)]
  · rfl

/-- The address computation is polynomial time in the binary lengths of its five operands. -/
theorem endpointMidpointAddress_mem_FP {T J L S P : List Bool → List Bool}
    (ht : T ∈ FP) (hj : J ∈ FP) (hl : L ∈ FP) (hs : S ∈ FP) (hp : P ∈ FP) :
    (fun data => targetPrefixReadWord (endpointMidpointAddress (Nat.fromBitsLE (T data))
      (Nat.fromBitsLE (J data)) (Nat.fromBitsLE (L data)) (Nat.fromBitsLE (S data))
      (Nat.fromBitsLE (P data)))) ∈ FP := by
  let delta data := Nat.fromBitsLE (T data) - Nat.fromBitsLE (P data)
  let spacing data := Nat.fromBitsLE (J data)
  let address data := delta data / spacing data
  have hd : (fun data => (delta data).bits) ∈ FP := binaryAddressSub_mem_FP ht hp
  have haddr : (fun data => (address data).bits) ∈ FP := by
    refine mem_FP_of_eq (binaryAddressDiv_mem_FP hd hj) fun data => ?_
    simp only [address, spacing, Nat.fromBitsLE_bits]
  have hmod := binaryAddressMod_mem_FP hd hj
  have hzero : FPPred (fun data => delta data % spacing data = 0) :=
    (binaryAddressLt_fpPred (constFn_mem_FP []) hmod).not.of_iff fun data => by
      change ¬0 < Nat.fromBitsLE ((Nat.fromBitsLE (delta data).bits % spacing data).bits) ↔ _
      simp only [Nat.fromBitsLE_bits, Nat.not_lt, Nat.le_zero]
  have hpos : FPPred (fun data => 0 < address data) :=
    (binaryAddressLt_fpPred (constFn_mem_FP []) haddr).of_iff fun data => by
      simp only [Nat.fromBitsLE_bits]
      rfl
  have hle : FPPred (fun data => address data ≤ Nat.fromBitsLE (L data)) :=
    (binaryAddressLt_fpPred hl haddr).not.of_iff fun data => by
      simp only [Nat.fromBitsLE_bits, not_lt]
  have hlt : FPPred (fun data => address data < Nat.fromBitsLE (S data)) :=
    (binaryAddressLt_fpPred haddr hs).of_iff fun data => by simp only [Nat.fromBitsLE_bits]
  refine mem_FP_of_eq (FPPred.ite_mem_FP (hzero.and (hpos.and (hle.and hlt)))
      (mem_FP_comp haddr (Cobham.cons_mem_FP true)) (constFn_mem_FP [false])) fun data => ?_
  unfold endpointMidpointAddress
  dsimp only [delta, spacing, address, Function.comp_apply]
  split_ifs <;> rfl

end Sandwich
