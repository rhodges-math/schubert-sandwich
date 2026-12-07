import SchubertSandwich.Paper.DyadicBitRequest
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatDivision

/-! # Signed place values are converted to binary magnitude offsets -/

namespace Sandwich

open Complexity RelativizedClasses

/-- Convert a digit request to an offset from the least significant numerator bit. -/
def endpointDigitOffset (precision : ℕ) (request : List Bool) : Option ℕ :=
  let magnitude := Nat.fromBitsLE (request.drop 2)
  if request[1]?.getD false then some (precision + magnitude)
  else if magnitude ≤ precision then some (precision - magnitude) else none

/-- An offset beyond the high end of the dyadic has answer zero. -/
theorem endpointDigitOffset_read (z position : ℤ) (precision : ℕ) :
    ((endpointDigitOffset precision (DyadicBitRequest.digit position).code).map
      z.natAbs.testBit).getD false = (DyadicBitRequest.digit position).read z precision := by
  simp only [endpointDigitOffset, DyadicBitRequest.code, List.drop_succ_cons, List.drop_zero,
    Nat.fromBitsLE_bits, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
    decide_eq_true_eq, DyadicBitRequest.read]
  by_cases negative : position < 0
  · have address : ((precision : ℤ) - position).toNat = precision + position.natAbs := by omega
    rw [ite_eq_left negative, ite_eq_left (by omega), address]
    rfl
  · have sign : (position.natAbs : ℤ) = position := by omega
    rw [ite_eq_right negative]
    by_cases fit : position.natAbs ≤ precision
    · have address : ((precision : ℤ) - position).toNat = precision - position.natAbs := by omega
      rw [ite_eq_left fit, ite_eq_left (by omega), address]
      rfl
    · rw [ite_eq_right fit, ite_eq_right (by omega)]
      rfl

/-- Write an offset under a true flag, or a false flag for a digit past the precision. -/
def endpointDigitOffsetCode (precision : ℕ) (request : List Bool) : List Bool :=
  match endpointDigitOffset precision request with
  | none => [false]
  | some address => true :: address.bits

/-- Computing the offset uses binary arithmetic, irrespective of the represented precision. -/
theorem endpointDigitOffsetCode_mem_FP {P : List Bool → ℕ} {R : List Bool → List Bool}
    (hp : DirectoryNat P) (hr : R ∈ FP) :
    (fun x => endpointDigitOffsetCode (P x) (R x)) ∈ FP := by
  let magnitude := DirectoryNat.read (drop_mem_FP hr (.const 2))
  let neg := FPPred.getBit hr (.const 1)
  let left := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (hp.add magnitude)
  let right := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (hp.sub magnitude)
  refine mem_FP_of_eq (FPPred.ite_mem_FP neg left (FPPred.ite_mem_FP (magnitude.le hp) right
    (constFn_mem_FP [false]))) fun x => ?_
  by_cases neg : (R x)[1]?.getD false = true <;>
    by_cases fits : Nat.fromBitsLE ((R x).drop 2) ≤ P x <;>
    simp [endpointDigitOffsetCode, endpointDigitOffset, neg, fits]

end Sandwich
