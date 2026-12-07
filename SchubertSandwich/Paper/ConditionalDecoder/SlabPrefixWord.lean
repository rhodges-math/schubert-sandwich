import SchubertSandwich.Paper.ConditionalDecoder.IndexedPrefixAddress
import SchubertSandwich.Paper.ConditionalDecoder.SlabLiteralCalls

/-! # Polynomial-time routing of the two kinds of prefix literal calls -/

namespace Sandwich

open Complexity RelativizedClasses

/-- A prefix literal is an immediate zero, the sign scan, or a single earlier digit. -/
def prefixLiteralResponse (b d L coordinate start bit shift : ℕ) (sign : List Bool)
    (child : ℕ → List Bool) : List Bool :=
  if bit = 0 then true :: sign
  else if shift ≤ bit - 1 then
    match targetPrefixReadIndex b d L coordinate start (bit - 1 - shift) with
    | some index => true :: child index
    | none => [false, false]
  else [false, false]

/-- Sign scans and individual child calls have short packed descriptors.
The prefix magnitude address does not require constructing the shifted numerator. -/
theorem prefixLiteralResponse_mem_FP {B D L I S R H Sign Child : List Bool → List Bool}
    (hb : B ∈ FP) (hd : D ∈ FP) (hl : L ∈ FP) (hi : I ∈ FP)
    (hs : S ∈ FP) (hr : R ∈ FP) (hh : H ∈ FP) (hSign : Sign ∈ FP) (hChild : Child ∈ FP) :
    (fun x => prefixLiteralResponse (Nat.fromBitsLE (B x)) (Nat.fromBitsLE (D x))
      (Nat.fromBitsLE (L x)) (Nat.fromBitsLE (I x)) (Nat.fromBitsLE (S x))
      (Nat.fromBitsLE (R x)) (Nat.fromBitsLE (H x)) (Sign x)
      (fun j => Child (pair x j.bits))) ∈ FP := by
  have hprev := mem_FP_comp hr binaryAddressPred_mem_FP
  have haddr := binaryAddressSub_mem_FP hprev hh
  have hcode := targetPrefixReadWord_mem_FP hb hd hl hi hs haddr
  have hrequest := mem_FP_comp (mem_FP_pair id_mem_FP (drop_mem_FP hcode (UnaryFn.const 1))) hChild
  have hBefore := binaryAddressLt_fpPred hprev hh
  have hZero := (binaryAddressLt_fpPred (constFn_mem_FP []) hr).not
  refine mem_FP_of_eq
    (FPPred.ite_mem_FP hZero (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) hSign)
      (FPPred.ite_mem_FP hBefore (constFn_mem_FP [false, false])
        (FPPred.ite_mem_FP (FPPred.getBit hcode (UnaryFn.const 0))
          (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) hrequest)
          (constFn_mem_FP [false, false])))) fun x => ?_
  unfold prefixLiteralResponse
  dsimp only [Function.comp_apply]
  change (if ¬0 < Nat.fromBitsLE (R x) then _ else _) = _
  simp only [binaryAddressPred, Nat.fromBitsLE_bits, Nat.not_lt, Nat.le_zero,
    List.singleton_append, id_eq]
  split
  · rfl
  · rename_i hn
    by_cases h : Nat.fromBitsLE (H x) ≤ Nat.fromBitsLE (R x) - 1
    · rw [ite_eq_right (Nat.not_lt.mpr h), ite_eq_left h]
      cases targetPrefixReadIndex (Nat.fromBitsLE (B x)) (Nat.fromBitsLE (D x))
        (Nat.fromBitsLE (L x)) (Nat.fromBitsLE (I x)) (Nat.fromBitsLE (S x))
        (Nat.fromBitsLE (R x) - 1 - Nat.fromBitsLE (H x)) <;> rfl
    · rw [ite_eq_left (Nat.lt_of_not_ge h), ite_eq_right h]

end Sandwich
