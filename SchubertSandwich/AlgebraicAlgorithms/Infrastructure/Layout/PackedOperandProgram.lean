import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Arithmetic.RegisterPhases

/-! # Building one packed wire operand by a fixed register program -/

namespace RelativizedClasses

open Complexity Complexity.TM LinearProgramming

private def operandSlots (a b c : Fin 13) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Fin 3 ↪ Fin 13 where
  toFun i := if i = 0 then a else if i = 1 then b else c
  inj' := by
    intro i j equal
    fin_cases i <;> fin_cases j <;> simp_all

@[simp] private theorem operandSlots_atZero (a b c : Fin 13)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : operandSlots a b c ab ac bc 0 = a := rfl

@[simp] private theorem operandSlots_atOne (a b c : Fin 13)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : operandSlots a b c ab ac bc 1 = b := rfl

@[simp] private theorem operandSlots_atTwo (a b c : Fin 13)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : operandSlots a b c ab ac bc 2 = c := rfl

private abbrev operandShiftBank := operandSlots 0 4 6 (by decide) (by decide) (by decide)
private abbrev operandShiftRow := operandSlots 1 3 7 (by decide) (by decide) (by decide)
private abbrev operandPadBank := operandSlots 6 5 8 (by decide) (by decide) (by decide)
private abbrev operandPadRow := operandSlots 7 5 9 (by decide) (by decide) (by decide)
private abbrev operandPadColumn := operandSlots 2 5 10 (by decide) (by decide) (by decide)
private abbrev operandAddRow := operandSlots 8 9 11 (by decide) (by decide) (by decide)
private abbrev operandAddColumn := operandSlots 11 10 12 (by decide) (by decide) (by decide)

private def operandPadDigit (_ : Unit) (bit _ : Bool) : Unit × Bool := ((), bit)

private noncomputable def operandPhases : List (TM 13) :=
  [embedWorkTM binaryShiftTM operandShiftBank,
    embedWorkTM binaryShiftTM operandShiftRow,
    embedWorkTM (parkedBinaryScanTM operandPadDigit ()) operandPadBank,
    embedWorkTM (parkedBinaryScanTM operandPadDigit ()) operandPadRow,
    embedWorkTM (parkedBinaryScanTM operandPadDigit ()) operandPadColumn,
    embedWorkTM (parkedBinaryScanTM rippleAddressDigit false) operandAddRow,
    embedWorkTM (parkedBinaryScanTM rippleAddressDigit false) operandAddColumn]

private theorem setDistinctOperand {frame : MachineTapes 13} {i j : Fin 13} {tape : Tape}
    (different : j ≠ i) : (frame.setWork i tape).work j = frame.work j :=
  MachineTapes.setWork_elsewhere _ different _

end RelativizedClasses
