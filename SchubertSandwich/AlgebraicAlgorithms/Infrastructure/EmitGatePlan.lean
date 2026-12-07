import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.GateControl
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.AdderControlWords
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.EmitCircuitDimensions
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RegisterTagDispatch
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.ParkedRegisterAppend

/-! # Executing a selected gate plan on parked operand registers -/

namespace RelativizedClasses

open Complexity Complexity.TM

private noncomputable def emitBinaryPlanTM {n : ℕ} (operand : ℕ → Fin n) (scratch : Fin n)
    (opcode : List Bool) (left right : ℕ) : TM n :=
  if h : operand left ≠ operand right ∧ operand left ≠ scratch ∧ operand right ≠ scratch then
    emitPairedCodeTM opcode (registerTriple (operand left) (operand right) scratch h.1 h.2.1 h.2.2)
  else emitOutputPrefixTM [false, false, false]

private theorem emitBinaryPlan_between {n inputLength cap : ℕ}
    (operand : ℕ → Fin n) (scratch : Fin n) (first : MachineTapes n)
    (ready : RegisterFrameReady first inputLength cap) (opcode : List Bool)
    (opLen : opcode.length = 3) (left right : ℕ) (data : ℕ → List Bool)
    (readLeft : first.work (operand left) = registerWord (data left))
    (readRight : first.work (operand right) = registerWord (data right))
    (leftFit : (data left).length ≤ cap) (rightFit : (data right).length ≤ cap)
    (blank : first.work scratch = parkedBlank)
    (spare : operand left ≠ operand right ∧ operand left ≠ scratch ∧ operand right ≠ scratch) :
    ∃ finish, WorkspaceBetween (emitBinaryPlanTM operand scratch opcode left right) first finish
      inputLength (6 * cap + 15) ∧ finish.Parked ∧
      finish.output.HasOutput (opcode ++ pair (data left) (data right)) := by
  let slots := registerTriple (operand left) (operand right) scratch spare.1 spare.2.1 spare.2.2
  have ample : pairInputWorkTime (data left) (data right) + 1 ≤ 3 * cap + 5 := by
    simp only [pairInputWorkTime]
    omega
  have lengths : (pair (data left) (data right)).length ≤ 3 * cap + 5 := by
    rw [pair_length]
    omega
  obtain ⟨finish, run, parked, value⟩ := emitPairedCode_between first (ready.mono (by omega))
    opcode (data left) (data right) slots readLeft readRight blank ample lengths
  refine ⟨finish, ?_, parked, value⟩
  rw [emitBinaryPlanTM, dite_eq_left spare]
  exact run.mono (by omega)

private theorem emitUnaryPlan_between {n inputLength cap : ℕ}
    (operand : ℕ → Fin n) (first : MachineTapes n) (ready : RegisterFrameReady first
      inputLength cap)
    (opcode : List Bool) (opLen : opcode.length = 3) (i : ℕ) (value : List Bool)
    (stored : first.work (operand i) = registerWord value) (len : value.length ≤ cap) :
    ∃ finish, WorkspaceBetween (emitRegisterCodeTM opcode (operand i)) first finish inputLength
      (6 * cap + 15) ∧ finish.Parked ∧ finish.output.HasOutput (opcode ++ value) := by
  obtain ⟨finish, run, parked, output⟩ := emitRegisterCode_between first
    (ready.mono (by omega : cap ≤ cap + 1)) opcode value (operand i) stored (by omega)
  exact ⟨finish, run.mono (by omega), parked, output⟩

end RelativizedClasses
