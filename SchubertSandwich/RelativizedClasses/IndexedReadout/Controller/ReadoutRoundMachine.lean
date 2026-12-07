import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.EmbeddedTapeMachine
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.LiteralLookupMachine
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.WorkTagMachine
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterTransducers
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.TransformRegister
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.PairParkedRegisters
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.PackedReadoutController
import Complexitylib.Models.TuringMachine.Subroutines.ResetTapes
import Complexitylib.Models.TuringMachine.Subroutines.CopyToVirtualInput

/-! # The tape layout and round controller for an indexed circuit -/

namespace RelativizedClasses

open Complexity Complexity.TM

private def scratchSlot {n k : ℕ} (start : ℕ) (fits : start + k ≤ n) (i : Fin k) : Fin n :=
  ⟨start + i.val, by have := i.isLt; omega⟩

/-- Place a work-to-work machine on one block and two separate registers. -/
def registerSlots {n k : ℕ} (start : ℕ) (fits : start + k ≤ n) (input result : Fin n)
    (unique : input ≠ result) (beforeInput : input.val < start)
    (beforeResult : result.val < start) :
    Fin (k + 2) ↪ Fin n := by
  let place : Fin (k + 2) → Fin n := fun i =>
    if h : i.val < k then scratchSlot start fits ⟨i.val, h⟩
    else if i.val = k then input else result
  refine ⟨place, ?_⟩
  intro i j equal
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  by_cases wi : i.val < k
  · by_cases wj : j.val < k
    · simp only [place, wi, wj, dite_true] at equal
      have coordinate := congrArg (fun slot : Fin n => slot.val) equal
      change start + i.val = start + j.val at coordinate
      omega
    · by_cases jInput : j.val = k
      · simp only [place, wi, jInput, Nat.lt_irrefl, dite_true, dite_false, ite_true] at equal
        have e := congrArg (fun slot : Fin n => slot.val) equal
        change start + i.val = input.val at e
        omega
      · simp only [place, wi, wj, jInput, dite_true, dite_false, ite_false] at equal
        have e := congrArg (fun slot : Fin n => slot.val) equal
        change start + i.val = result.val at e
        omega
  · by_cases wj : j.val < k
    · by_cases iInput : i.val = k
      · simp only [place, wj, iInput, Nat.lt_irrefl, dite_true, dite_false, ite_true] at equal
        have e := congrArg (fun slot : Fin n => slot.val) equal
        change input.val = start + j.val at e
        omega
      · simp only [place, wi, wj, iInput, dite_true, dite_false, ite_false] at equal
        have e := congrArg (fun slot : Fin n => slot.val) equal
        change result.val = start + j.val at e
        omega
    · by_cases iInput : i.val = k <;> by_cases jInput : j.val = k
      · omega
      · simp only [place, wj, iInput, jInput, Nat.lt_irrefl, dite_false, ite_false,
          ite_true] at equal
        exact False.elim (unique equal)
      · simp only [place, wi, iInput, jInput, Nat.lt_irrefl, dite_false, ite_false,
          ite_true] at equal
        exact False.elim (unique equal.symm)
      · omega

/-- The two selected registers are the exact virtual input and result of the callback. -/
@[simp] theorem registerSlots_input {n k : ℕ} (start : ℕ) (fits : start + k ≤ n)
    (input result : Fin n) (unique : input ≠ result)
    (beforeInput : input.val < start) (beforeResult : result.val < start) :
    registerSlots start fits input result unique beforeInput beforeResult (callbackInputTape k) =
      input := by
  change (if h : k < k then scratchSlot start fits ⟨k, h⟩
    else if k = k then input else result) = input
  simp

/-- Slot one of the embedded block is the destination register. -/
@[simp] theorem registerSlots_result {n k : ℕ} (start : ℕ) (fits : start + k ≤ n)
    (input result : Fin n) (unique : input ≠ result)
    (beforeInput : input.val < start) (beforeResult : result.val < start) :
    registerSlots start fits input result unique beforeInput beforeResult (Fin.last (k + 1)) =
      result := by
  change (if h : k + 1 < k then scratchSlot start fits ⟨k + 1, h⟩
    else if k + 1 = k then input else result) = result
  simp

/-- The fixed machines used by the readout. Their combined state spaces are finite. -/
structure IndexedReadoutMachines where
  /-- Work tapes of the circuit descriptor. -/
  descriptorTapes : ℕ
  /-- The connection-description transcriber. -/
  descriptor : TM descriptorTapes
  /-- The tag computation on a compact controller frame. -/
  tag : RegisterTransform packedReadoutTag
  /-- The compact descriptor or literal address writer. -/
  payload : RegisterTransform packedReadoutPayload
  /-- The next-state arithmetic. -/
  update : RegisterTransform packedReadoutNext

/-- Eleven shared tape slots precede the reusable subroutine scratch. -/
def IndexedReadoutMachines.count (m : IndexedReadoutMachines) : ℕ :=
  11 + m.descriptorTapes + m.tag.workCount + m.payload.workCount + m.update.workCount

namespace IndexedReadoutMachines

private def reg (m : IndexedReadoutMachines) (i : Fin 11) : Fin m.count :=
  ⟨i.val, by have := i.isLt; unfold count; omega⟩

/-- At round boundaries this register has the zero active tag or the one final tag. -/
def stateSlot (m : IndexedReadoutMachines) : Fin m.count := m.reg 0

/-- A fixed unary register gives the shared scratch capacity. -/
def capacitySlot (m : IndexedReadoutMachines) : Fin m.count := m.reg 1

/-- Register holding the current two-bit dispatch tag. -/
def tagSlot (m : IndexedReadoutMachines) : Fin m.count := m.reg 2
/-- Register holding the current query payload. -/
def payloadSlot (m : IndexedReadoutMachines) : Fin m.count := m.reg 3
/-- Register holding the reply before its head is rewound. -/
def replySlot (m : IndexedReadoutMachines) : Fin m.count := m.reg 4
/-- Register holding the parked reply word. -/
def savedReplySlot (m : IndexedReadoutMachines) : Fin m.count := m.reg 5
/-- Register holding the packed state and its reply. -/
def pairSlot (m : IndexedReadoutMachines) : Fin m.count := m.reg 6
/-- Register holding the parked successor state. -/
def nextSlot (m : IndexedReadoutMachines) : Fin m.count := m.reg 7
/-- Destination of the tag transform before transfer to its register. -/
def tagRawSlot (m : IndexedReadoutMachines) : Fin m.count := m.reg 8
/-- Destination of the payload transform before transfer to its register. -/
def payloadRawSlot (m : IndexedReadoutMachines) : Fin m.count := m.reg 9
/-- Destination of the update transform before transfer to the state register. -/
def nextRawSlot (m : IndexedReadoutMachines) : Fin m.count := m.reg 10

private theorem reg_ne {m : IndexedReadoutMachines} {i j : Fin 11} (h : i ≠ j) :
    m.reg i ≠ m.reg j :=
  fun eq => h (Fin.ext (congrArg (fun slot : Fin m.count => slot.val) eq))

/-- The tag transcriber reads the saved state and writes separate scratch. -/
def tagSlots (m : IndexedReadoutMachines) : Fin (m.tag.workCount + 2) ↪ Fin m.count :=
  registerSlots (11 + m.descriptorTapes) (by unfold count; omega)
      m.stateSlot m.tagRawSlot (reg_ne (by decide))
      (by change 0 < _; omega) (by change 8 < _; omega)

/-- The tag transform placed in its assigned work registers. -/
noncomputable def tagMachine (m : IndexedReadoutMachines) : TM m.count :=
  transformRegisterTM m.tag m.tagSlots m.tagSlot

/-- The address writer has disjoint scratch and the same saved input. -/
def payloadSlots (m : IndexedReadoutMachines) : Fin (m.payload.workCount + 2) ↪ Fin m.count :=
  registerSlots (11 + m.descriptorTapes + m.tag.workCount) (by unfold count; omega)
      m.stateSlot m.payloadRawSlot (reg_ne (by decide))
      (by change 0 < _; omega) (by change 9 < _; omega)

/-- The payload transform placed in its assigned work registers. -/
noncomputable def payloadMachine (m : IndexedReadoutMachines) : TM m.count :=
  transformRegisterTM m.payload m.payloadSlots m.payloadSlot

/-- The next-state transcriber reads the paired state and reply. -/
def updateSlots (m : IndexedReadoutMachines) : Fin (m.update.workCount + 2) ↪ Fin m.count :=
  registerSlots (11 + m.descriptorTapes + m.tag.workCount + m.payload.workCount)
      (by unfold count; omega) m.pairSlot m.nextRawSlot (reg_ne (by decide))
      (by change 6 < _; omega) (by change 10 < _; omega)

/-- The successor-state transform placed in its assigned work registers. -/
noncomputable def updateMachine (m : IndexedReadoutMachines) : TM m.count :=
  transformRegisterTM m.update m.updateSlots m.nextSlot

/-- The uniform descriptor reads the compact query and writes the reply. -/
def descriptorSlots (m : IndexedReadoutMachines) : Fin (m.descriptorTapes + 2) ↪ Fin m.count :=
  registerSlots 11 (by unfold count; omega) m.payloadSlot m.replySlot (reg_ne (by decide))
      (by change 3 < 11; decide) (by change 4 < 11; decide)

/-- The circuit descriptor placed in its assigned work registers. -/
noncomputable def descriptorMachine (m : IndexedReadoutMachines) : TM m.count :=
  embedWorkTM m.descriptor.applyTM m.descriptorSlots

/-- The work registers of an addressed bit read. -/
def literalSlots (m : IndexedReadoutMachines) : Fin 2 ↪ Fin m.count :=
  ⟨![m.payloadSlot, m.replySlot], by
    intro i j equal
    fin_cases i <;> fin_cases j <;> simp_all [payloadSlot, replySlot, reg, Fin.ext_iff]⟩

/-- The addressed bit reader placed in its assigned work registers. -/
noncomputable def literalMachine (m : IndexedReadoutMachines) : TM m.count :=
  embedWorkTM literalLookupTM m.literalSlots

/-- Dispatch on the two parked bits. Internal updates leave the reply register empty. -/
noncomputable def readReply (m : IndexedReadoutMachines) : TM m.count :=
  workTagTM m.tagSlot skipTM
    (workTagTM m.tagSlot m.descriptorMachine m.literalMachine)

/-- The work registers used to pack the state and reply. -/
def pairSlots (m : IndexedReadoutMachines) : Fin 3 ↪ Fin m.count :=
  ⟨![m.stateSlot, m.savedReplySlot, m.pairSlot], by
    intro i j equal
    fin_cases i <;> fin_cases j <;>
      simp_all [stateSlot, savedReplySlot, pairSlot, reg, Fin.ext_iff]⟩

/-- Pair the state and short reply without ever pairing the literal input. -/
noncomputable def pairMachine (m : IndexedReadoutMachines) : TM m.count :=
  pairParkedRegistersTM m.pairSlots

/-- Before moving the next word into the state register, retain only it and the capacity. -/
def cleanupTargets (m : IndexedReadoutMachines) : List (Fin m.count) :=
  (List.finRange m.count).filter fun i => i ≠ m.capacitySlot ∧ i ≠ m.nextSlot

/-- One round computes its tag, makes its one optional query, advances the word and resets
scratch. -/
noncomputable def round (m : IndexedReadoutMachines) : TM m.count :=
  seqTM m.tagMachine
    (seqTM m.payloadMachine
      (seqTM m.readReply
        (seqTM (rewindWorkTM m.replySlot)
          (seqTM (copyToVirtualInputTM m.replySlot m.savedReplySlot)
            (seqTM m.pairMachine (seqTM m.updateMachine
              (seqTM (resetTapesTM m.cleanupTargets m.capacitySlot)
                (seqTM (copyToVirtualInputTM m.nextSlot m.stateSlot)
                  (resetTapesTM [m.nextSlot] m.capacitySlot)))))))))

end IndexedReadoutMachines

end RelativizedClasses
