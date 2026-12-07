import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.Layout.OutputRegisterAppend
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Binary.CursorFrames
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PairParkedRegisters

/-! # Writing unary and binary gate descriptions from prepared operands -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Write a short opcode followed by one canonical stored word. -/
def emitRegisterCodeTM {n : ℕ} (opcode : List Bool) (source : Fin n) : TM n :=
  seqTM (emitOutputPrefixTM opcode) (emitFromRegisterTM source)

/-- Appending a stored operand to the opcode writes the exact gate code. -/
theorem emitRegisterCode_between {n inputLength capacity : ℕ}
    (first : MachineTapes n) (ready : RegisterFrameReady first inputLength capacity)
    (opcode value : List Bool) (source : Fin n) (stored : first.work source = registerWord value)
    (positive : 1 ≤ capacity) :
    ∃ finish, WorkspaceBetween (emitRegisterCodeTM opcode source) first finish inputLength
        (capacity + opcode.length + value.length + 1) ∧
      finish.Parked ∧ finish.output.HasOutput (opcode ++ value) := by
  have blank : first.output.HasBinaryPrefix [] := by
    rw [ready.outputBlank]
    exact binaryWordCursor_prefix []
  have init : (first.atState ()).WithinDecisionSpace inputLength capacity :=
    first.within _ ready.fits ready.inputHead (by rw [ready.outputBlank]; rfl)
  obtain ⟨middle, started, parked, _, work, prefixWord⟩ :=
    emitOutputPrefix_between opcode first ready.parked ready.markers init positive [] blank
  have prefixFits : middle.output.HasBinaryPrefix opcode := by
    simpa only [List.nil_append] using prefixWord
  have cursor : (middle.work source).HasBinarySuffix value := by
    rw [work, stored]
    exact binaryWordCursor_suffix value 0
  have middleFit : (middle.atState ()).WithinDecisionSpace inputLength
      (capacity + opcode.length) := by
    obtain ⟨time, trace⟩ := started.2
    exact started.1 _ (TM.reaches_of_reachesIn trace)
  obtain ⟨finish, appended, lastParked, _, exactWord⟩ :=
    emitFromRegister_between middle parked source cursor prefixFits middleFit
  have together := (started.mono (by omega : capacity + opcode.length ≤
    capacity + opcode.length + value.length + 1)).seq_parked
      (by omega) (ready.markers.cfg _) parked appended
  exact ⟨finish, together, lastParked, exactWord.hasOutput⟩

/-- Pair two stored values in a fresh register before writing the opcode and pair. -/
noncomputable def emitPairedCodeTM {n : ℕ} (opcode : List Bool)
    (slots : Fin 3 ↪ Fin n) : TM n :=
  seqTM (pairParkedRegistersTM slots) (emitRegisterCodeTM opcode (slots 2))

/-- The binary output has the required paired encoding and keeps a linear workspace bound. -/
theorem emitPairedCode_between {n inputLength capacity : ℕ}
    (first : MachineTapes n) (ready : RegisterFrameReady first inputLength capacity)
    (opcode left right : List Bool) (slots : Fin 3 ↪ Fin n)
    (storedA : first.work (slots 0) = registerWord left)
    (storedB : first.work (slots 1) = registerWord right)
    (blank : first.work (slots 2) = parkedBlank)
    (fits : pairInputWorkTime left right + 1 ≤ capacity)
    (packetLength : (pair left right).length ≤ capacity) :
    ∃ finish, WorkspaceBetween (emitPairedCodeTM opcode slots) first finish inputLength
        (2 * capacity + opcode.length + 2) ∧
      finish.Parked ∧ finish.output.HasOutput (opcode ++ pair left right) := by
  obtain ⟨middle, paired, parked, markers, regFit, input, output, stored, _⟩ :=
    pairParkedRegisters_run slots first left right inputLength capacity
      ready.parked ready.markers ready.fits ready.inputHead ready.outputBlank storedA storedB
        blank fits
  have middleReady : RegisterFrameReady middle inputLength capacity :=
    ⟨parked, markers, regFit, input.symm ▸ ready.inputHead, output⟩
  have positive : 1 ≤ capacity := by omega
  obtain ⟨finish, emitted, lastParked, result⟩ :=
    emitRegisterCode_between middle middleReady opcode (pair left right) (slots 2) stored positive
  have run := (paired.mono (by omega : 2 * capacity + 2 ≤
    2 * capacity + opcode.length + 2)).seq_parked (by omega) (ready.markers.cfg _)
    parked (emitted.mono (by omega))
  exact ⟨finish, run, lastParked, result⟩

end RelativizedClasses
