import SchubertSandwich.Paper.ConditionalDecoder.TargetSlabRequest
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision

/-! # Binary addresses across the inserted derivative-coordinate block -/

namespace Sandwich

open Complexity RelativizedClasses

/-- A transported atom has zero exponents at every auxiliary coordinate. -/
def squaredSlabSlotRetained (base aux slot : ℕ) : Prop :=
  slot % 3 ^ (base + aux) < 3 ^ base

/-- The auxiliary-coordinate test uses a decidable comparison of natural numbers. -/
instance (base aux slot : ℕ) : Decidable (squaredSlabSlotRetained base aux slot) :=
  inferInstanceAs (Decidable (_ < _))

/-- Delete the auxiliary block and lower the free output digit past it. -/
def squaredSlabSlotContract (base aux slot : ℕ) : ℕ :=
  slot % 3 ^ (base + aux) + (slot / 3 ^ (base + aux)) * 3 ^ base

/-- The retained-slot test compares two compact numerals. -/
theorem squaredSlabSlotRetained_fpPred {A E S : List Bool → ℕ}
    (ha : UnaryFn A) (he : UnaryFn E) (hs : (fun x => (S x).bits) ∈ FP) :
    FPPred (fun x => squaredSlabSlotRetained (A x) (E x) (S x)) := by
  have hlarge := unaryPowThree_bits_mem_FP (ha.add he)
  have hsmall := unaryPowThree_bits_mem_FP ha
  have hrem := binaryAddressMod_mem_FP hs hlarge
  exact (binaryAddressLt_fpPred hrem hsmall).of_iff fun x => by
    simp [squaredSlabSlotRetained, Nat.fromBitsLE_bits]

/-- Contracting a dense slot needs only binary arithmetic with polynomial-length numerals. -/
theorem squaredSlabSlotContract_bits_mem_FP {A E S : List Bool → ℕ}
    (ha : UnaryFn A) (he : UnaryFn E) (hs : (fun x => (S x).bits) ∈ FP) :
    (fun x => (squaredSlabSlotContract (A x) (E x) (S x)).bits) ∈ FP := by
  have hlarge := unaryPowThree_bits_mem_FP (ha.add he)
  have hsmall := unaryPowThree_bits_mem_FP ha
  have hrem := binaryAddressMod_mem_FP hs hlarge
  have hquot := binaryAddressDiv_mem_FP hs hlarge
  have hhigh := binaryAddressMul_mem_FP hquot hsmall
  simpa only [squaredSlabSlotContract, Nat.fromBitsLE_bits] using binaryAddressAdd_mem_FP hrem hhigh

private theorem auxRadix_mono (base aux : ℕ) : 3 ^ base ≤ 3 ^ (base + aux) :=
  Nat.pow_le_pow_right (by decide) (by omega)

end Sandwich
