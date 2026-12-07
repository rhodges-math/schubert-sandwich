import SchubertSandwich.Paper.ConditionalDecoder.SlabShortCoefficientWords
import SchubertSandwich.Paper.ConditionalDecoder.RootParameterBounds
import SchubertSandwich.Paper.ConditionalDecoder.ShiftedAtomBounds
import SchubertSandwich.Encodings.NaturalBits

/-! # Only short binary exponents are materialized by the slab reader -/

namespace Sandwich

open Complexity RelativizedClasses Encodings

/-- The radius exponent is computed directly by binary multiplication. -/
theorem targetRadiusExponent_bits_mem_FP {D L : List Bool → List Bool} (hd : D ∈ FP) (hl : L ∈ FP) :
    (fun x => (targetRadiusExponent (Nat.fromBitsLE (D x)) (Nat.fromBitsLE (L x))).bits) ∈ FP := by
  let two := constFn_mem_FP (2 : ℕ).bits
  let four := constFn_mem_FP (4 : ℕ).bits
  refine mem_FP_of_eq (binaryAddressMul_mem_FP (binaryAddressMul_mem_FP four hd)
    (binaryAddressAdd_mem_FP hl two)) fun _ => ?_
  simp [targetRadiusExponent, Nat.fromBitsLE_bits]

/-- The common exponent before multiplying by the radix width is also a short binary word. -/
theorem slabShiftBudget_bits_mem_FP {D L : List Bool → List Bool} (hd : D ∈ FP) (hl : L ∈ FP) :
    (fun x => (slabShiftBudget (Nat.fromBitsLE (D x)) (Nat.fromBitsLE (L x))).bits) ∈ FP := by
  refine mem_FP_of_eq (binaryAddressMul_mem_FP (constFn_mem_FP (2 : ℕ).bits)
    (targetRadiusExponent_bits_mem_FP hd hl)) fun _ => ?_
  simp [slabShiftBudget, Nat.fromBitsLE_bits]

/-- Every shift is the radix width times the difference between the budget and a short exponent. -/
def slabShift (b d L exponent : ℕ) : ℕ := b * (slabShiftBudget d L - exponent)

/-- A binary mantissa shift can be computed without expanding any dyadic coefficients. -/
theorem slabShift_bits_mem_FP {B D L R : List Bool → List Bool}
    (hb : B ∈ FP) (hd : D ∈ FP) (hl : L ∈ FP) (hr : R ∈ FP) :
    (fun x => (slabShift (Nat.fromBitsLE (B x)) (Nat.fromBitsLE (D x))
      (Nat.fromBitsLE (L x)) (Nat.fromBitsLE (R x))).bits) ∈ FP := by
  have hsub := binaryAddressSub_mem_FP (slabShiftBudget_bits_mem_FP hd hl) hr
  refine mem_FP_of_eq (binaryAddressMul_mem_FP hb hsub) fun _ => ?_
  simp [slabShift, Nat.fromBitsLE_bits]

end Sandwich
