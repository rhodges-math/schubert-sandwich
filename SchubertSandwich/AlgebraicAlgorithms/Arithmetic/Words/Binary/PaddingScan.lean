import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.AdderPackedAddresses
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.RegisterScan

/-! # Fixed-width zero extension by a tape-bounded scan -/

namespace RelativizedClasses

open Complexity

private theorem addressAtWidth_succ (width : ℕ) (b : Bool) (bits : List Bool) :
    addressAtWidth (width + 1) (b :: bits) = b :: addressAtWidth width bits := by
  unfold addressAtWidth
  simp only [List.cons_append, List.take_succ_cons]
  rw [List.replicate_succ', ← List.append_assoc]
  apply congrArg (b :: ·)
  apply List.take_append_of_le_length
  simp

/-- Repad one operand using the other register solely as a length clock. -/
theorem binaryZipScan_pad (operand clock : List Bool) :
    binaryZipScan (fun () bit _ => ((), bit)) () operand clock =
      addressAtWidth clock.length operand := by
  induction clock generalizing operand with
  | nil => rfl
  | cons mark clock ih =>
    cases operand with
    | nil =>
      simp only [binaryZipScan, List.getElem?_nil, List.drop_nil, ih, addressAtWidth,
        List.nil_append, List.length_cons, List.replicate_succ, List.take_succ_cons,
        Option.getD_none]
    | cons bit operand =>
      simp only [binaryZipScan, List.getElem?_cons_zero, Option.getD_some, List.drop_succ_cons,
        List.drop_zero, ih,
        List.length_cons, addressAtWidth_succ]

/-- Pad a word on the high side, or truncate it if the clock is shorter. The workspace is
linear in the clock length and the original operands are preserved. -/
theorem binaryPad_between (input output : Tape)
    (inputSafe : TM.Parked input) (outputSafe : TM.Parked output) (inputLength : ℕ)
    (inputHead : input.head ≤ inputLength + 1) (outputHead : output.head = 1)
    (operand clock : List Bool) :
    let step := fun (_ : Unit) (bit _ : Bool) => ((), bit)
    WorkspaceBetween (binaryRegisterScanTM step ())
      (binaryRegisterScanFrame input output operand clock [] 0 0)
      (binaryRegisterScanFrame input output operand clock (addressAtWidth clock.length operand)
        clock.length clock.length) inputLength (clock.length + 2) := by
  let step := fun (_ : Unit) (bit _ : Bool) => ((), bit)
  have run := binaryRegisterScan_between step () input output inputSafe outputSafe inputLength
    inputHead outputHead operand clock
  simpa only [step, binaryZipScan_pad] using run

end RelativizedClasses
