import SchubertSandwich.PolynomialSystems.DecoderEncoding.ShiftedCoefficientReads
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryAddressDivision
import Complexitylib.Classes.P.NatCodes

/-! # Read one shifted signed coefficient from its compact code -/

namespace PolynomialSystems

open Complexity RelativizedClasses

/-- The code stores sign, exact mantissa magnitude and binary shift. -/
def ShiftedCoefficient.code (coefficient : ShiftedCoefficient) : List Bool :=
  decide (coefficient.mantissa < 0) :: pair coefficient.mantissa.natAbs.bits coefficient.shift.bits

/-- Return a single indexed bit, coercing an index outside the mantissa to zero. -/
def readShiftedCoefficient (code address : List Bool) : Bool :=
  let index := Nat.fromBitsLE address
  let magnitude := pairFst (code.drop 1)
  let shift := Nat.fromBitsLE (pairSnd (code.drop 1))
  if index = 0 then code[0]?.getD false
  else if index - 1 < shift then false
  else magnitude[index - 1 - shift]?.getD false

private theorem bitsAt_eq_testBit (n i : ℕ) : n.bits[i]?.getD false = n.testBit i := by
  by_cases hi : i < n.bits.length
  · have h := Nat.size_eq_bits_len n
    rw [← Nat.toBitsLE_size, toBitsLE_eq_map_range, List.getElem?_map, List.getElem?_range]
    · exact Nat.testBit_eq_decide_div_mod_eq.symm
    · simpa only [h] using hi
  have hb : n < 2 ^ i := Nat.size_le.mp (by have h := Nat.size_eq_bits_len n; omega)
  rw [List.getElem?_eq_none (Nat.le_of_not_gt hi), Option.getD_none,
    Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hb]
  rfl

/-- No whole shifted magnitude is created by the bit reader. -/
theorem readShiftedCoefficient_spec (c : ShiftedCoefficient) (address : ℕ) :
    readShiftedCoefficient c.code address.bits = c.read address := by
  cases address with
  | zero => rfl
  | succ i =>
    unfold readShiftedCoefficient ShiftedCoefficient.code
    simp only [Nat.fromBitsLE_bits, Nat.succ_ne_zero, ite_false, List.drop_succ_cons,
      List.drop_zero, pairFst_pair, pairSnd_pair, Nat.add_sub_cancel]
    rw [ShiftedCoefficient.read, bitsAt_eq_testBit]
    by_cases h : i < c.shift
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_gt h]

/-- A possibly large bit address is compared in binary before a bounded mantissa access. -/
theorem readShiftedCoefficient_mem_FP {V A : List Bool → List Bool} (hv : V ∈ FP) (ha : A ∈ FP) :
    (fun x => [readShiftedCoefficient (V x) (A x)]) ∈ FP := by
  have base := drop_mem_FP hv (UnaryFn.const 1)
  have magnitude := mem_FP_comp base pairFst_mem_FP
  have shift := mem_FP_comp base pairSnd_mem_FP
  have prev := mem_FP_comp ha binaryAddressPred_mem_FP
  have valueAddress := binaryAddressSub_mem_FP prev shift
  have output := getBit_mem_FP magnitude (UnaryFn.fromBitsLE_min valueAddress (UnaryFn.length
    magnitude))
  have hzero : FPPred (fun x => Nat.fromBitsLE (A x) = 0) :=
    (binaryAddressLt_fpPred (constFn_mem_FP []) ha).not.of_iff fun x => by
      change (¬0 < Nat.fromBitsLE (A x)) ↔ _
      omega
  have sign := getBit_mem_FP hv (UnaryFn.const 0)
  have before := binaryAddressLt_fpPred prev shift
  refine mem_FP_of_eq (FPPred.ite_mem_FP hzero sign
    (FPPred.ite_mem_FP before (constFn_mem_FP [false]) output)) fun x => ?_
  unfold readShiftedCoefficient
  simp only [Function.comp_apply, binaryAddressPred, Nat.fromBitsLE_bits]
  split
  · rfl
  · split
    · rfl
    · congr 1
      by_cases h : Nat.fromBitsLE (A x) - 1 - Nat.fromBitsLE (pairSnd (List.drop 1 (V x))) ≤
          (pairFst (List.drop 1 (V x))).length
      · rw [min_eq_left h]
      · rw [min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge h)), List.getElem?_eq_none le_rfl,
          List.getElem?_eq_none (Nat.le_of_lt (Nat.lt_of_not_ge h))]

end PolynomialSystems

