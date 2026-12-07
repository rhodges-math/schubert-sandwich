import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision
import SchubertSandwich.Paper.ConditionalTargetPrefixBits

/-! # Earlier-address queries in compact binary form -/

namespace Sandwich

open RelativizedClasses Encodings Complexity

/-- Read a one-based coordinate's potential earlier digit from the binary slot of a prefix. -/
def targetPrefixReadIndex (b d L coordinate s j : ℕ) : Option ℕ :=
  let k := d * L - j / b
  let r := k / coordinate
  if j % b = 0 ∧ k % coordinate = 0 ∧ 0 < r ∧ r ≤ L ∧ r < s then some (r - 1) else none

/-- A present compact address has a leading tag and a little-endian index. -/
def targetPrefixReadWord : Option ℕ → List Bool
  | none => [false]
  | some r => true :: r.bits

/-- The two quotient and remainder tests take polynomial time in the metadata and bit index. -/
theorem targetPrefixReadWord_mem_FP {B D L I S J : List Bool → List Bool}
    (hB : B ∈ FP) (hD : D ∈ FP) (hL : L ∈ FP) (hI : I ∈ FP) (hS : S ∈ FP) (hJ : J ∈ FP) :
    (fun data => targetPrefixReadWord (targetPrefixReadIndex
      (Nat.fromBitsLE (B data)) (Nat.fromBitsLE (D data)) (Nat.fromBitsLE (L data))
      (Nat.fromBitsLE (I data)) (Nat.fromBitsLE (S data)) (Nat.fromBitsLE (J data)))) ∈ FP := by
  let b data := Nat.fromBitsLE (B data)
  let d data := Nat.fromBitsLE (D data)
  let l data := Nat.fromBitsLE (L data)
  let i data := Nat.fromBitsLE (I data)
  let s data := Nat.fromBitsLE (S data)
  let j data := Nat.fromBitsLE (J data)
  let k data := d data * l data - j data / b data
  let r data := k data / i data
  have hk : (fun data => (k data).bits) ∈ FP := by
    refine mem_FP_of_eq (binaryAddressSub_mem_FP (binaryAddressMul_mem_FP hD hL)
      (binaryAddressDiv_mem_FP hJ hB)) fun data => ?_
    simp only [k, b, d, l, j, Nat.fromBitsLE_bits]
  have hr : (fun data => (r data).bits) ∈ FP := by
    refine mem_FP_of_eq (binaryAddressDiv_mem_FP hk hI) fun data => ?_
    simp only [r, i, Nat.fromBitsLE_bits]
  have hrem₁ := binaryAddressMod_mem_FP hJ hB
  have hrem₂ := binaryAddressMod_mem_FP hk hI
  have hnil : Nat.fromBitsLE ([] : List Bool) = 0 := rfl
  have hzero₁ : FPPred (fun data => j data % b data = 0) :=
    (binaryAddressLt_fpPred (constFn_mem_FP []) hrem₁).not.of_iff fun data => by
      simp only [hnil, Nat.fromBitsLE_bits, b, j]
      omega
  have hzero₂ : FPPred (fun data => k data % i data = 0) :=
    (binaryAddressLt_fpPred (constFn_mem_FP []) hrem₂).not.of_iff fun data => by
      simp only [hnil, Nat.fromBitsLE_bits, i]
      omega
  have hpos : FPPred (fun data => 0 < r data) :=
    (binaryAddressLt_fpPred (constFn_mem_FP []) hr).of_iff fun data => by
      simp only [hnil, Nat.fromBitsLE_bits]
  have hle : FPPred (fun data => r data ≤ l data) :=
    (binaryAddressLt_fpPred hL hr).not.of_iff fun data => by
      simp only [Nat.fromBitsLE_bits, l, not_lt]
  have hlt : FPPred (fun data => r data < s data) :=
    (binaryAddressLt_fpPred hr hS).of_iff fun data => by
      simp only [Nat.fromBitsLE_bits, s]
  have hp : (fun data => (r data - 1).bits) ∈ FP := by
    refine mem_FP_of_eq (mem_FP_comp hr binaryAddressPred_mem_FP) fun data => ?_
    exact binaryAddressPred_bits _
  have hpass := hzero₁.and (hzero₂.and (hpos.and (hle.and hlt)))
  refine mem_FP_of_eq (FPPred.ite_mem_FP hpass (mem_FP_comp hp (Cobham.cons_mem_FP true))
    (constFn_mem_FP [false])) fun data => ?_
  change (if j data % b data = 0 ∧ k data % i data = 0 ∧ 0 < r data ∧ r data ≤ l data ∧
        r data < s data then true :: (r data - 1).bits else [false]) =
    targetPrefixReadWord (if j data % b data = 0 ∧ k data % i data = 0 ∧ 0 < r data ∧
      r data ≤ l data ∧ r data < s data then some (r data - 1) else none)
  split <;> rfl

end Sandwich
