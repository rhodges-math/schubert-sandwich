import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutBootCallback
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutBootHeader
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutFramePackets

/-! # Place setup registers and isolate the descriptor's scratch -/

namespace RelativizedClasses

open Complexity Complexity.TM

private def callOffset (k i : ℕ) : ℕ := min i k

private theorem callOffset_eq_iff {k : ℕ} {i j : Fin (k + 2)}
    (hi : i.val ≠ k) (hj : j.val ≠ k) :
    callOffset k i.val = callOffset k j.val ↔ i.val = j.val := by
  constructor
  · intro eq
    unfold callOffset at eq
    have hi' := i.isLt
    have hj' := j.isLt
    simp only [Nat.min_def] at eq
    split at eq <;> split at eq <;> omega
  · exact congrArg (callOffset k)

/-- Put the short input in its existing slot and all scratch in a disjoint later block. -/
def bootCallSlots {k n : ℕ} (start : ℕ) (fits : start + k + 1 ≤ n)
    (virtual : Fin n) (before : virtual.val < start) : Fin (k + 2) ↪ Fin n := by
  let place (i : Fin (k + 2)) : Fin n :=
    if i.val = k then virtual
    else ⟨start + callOffset k i.val, by
      have h : callOffset k i.val ≤ k := min_le_right _ _
      omega⟩
  refine ⟨place, ?_⟩
  intro i j eq
  have hv := congrArg Fin.val eq
  change (place i).val = (place j).val at hv
  apply Fin.ext
  by_cases hi : i.val = k <;> by_cases hj : j.val = k
  · omega
  · simp only [place, hi, hj, ite_true, ite_false] at hv
    change virtual.val = start + callOffset k j.val at hv
    omega
  · simp only [place, hi, hj, ite_true, ite_false] at hv
    change start + callOffset k i.val = virtual.val at hv
    omega
  · simp only [place, hi, hj, ite_false] at hv
    change start + callOffset k i.val = start + callOffset k j.val at hv
    exact (callOffset_eq_iff hi hj).mp (by omega)

/-- The virtual input tape uses the retained register. -/
theorem bootCallSlots_input {k n start : ℕ} {fits : start + k + 1 ≤ n}
    {virtual : Fin n} {before : virtual.val < start} :
    readoutCallRequest (bootCallSlots (k := k) start fits virtual before) = virtual := by
  change (if (callbackInputTape k).val = k then virtual else _) = virtual
  exact ite_eq_left (show (callbackInputTape k).val = k from rfl)

/-- Every selected tape is the virtual input or belongs to the indicated scratch block. -/
theorem bootCallSlots_bounds {k n start : ℕ} {fits : start + k + 1 ≤ n}
    {virtual : Fin n} {before : virtual.val < start} (i : Fin (k + 2)) :
    bootCallSlots start fits virtual before i = virtual ∨
      start ≤ (bootCallSlots start fits virtual before i).val ∧
        (bootCallSlots start fits virtual before i).val < start + k + 1 := by
  by_cases hi : i.val = k
  · left
    change (if i.val = k then virtual else _) = virtual
    rw [ite_eq_left hi]
  · right
    have key : (bootCallSlots start fits virtual before i).val = start + callOffset k i.val := by
      change (if i.val = k then virtual else _).val = _
      rw [ite_eq_right hi]
    rw [key]
    have h : callOffset k i.val ≤ k := min_le_right _ _
    omega

/-- An embedded call can start in the existing frame when its selected tapes match the packet. -/
theorem shortCallback_embed_eq {k n : ℕ} (machine : TM k) (slots : Fin (k + 2) ↪ Fin n)
    (tapes : MachineTapes n) (packet : List Bool) (input : Tape) (inputSame : tapes.input = input)
    (outBlank : tapes.output = parkedBlank)
    (packetReady : tapes.work (readoutCallRequest slots) = registerWord packet)
    (scratchReady : ∀ i, i ≠ callbackInputTape k → tapes.work (slots i) = parkedBlank) :
    (shortCallbackEntry machine input packet).embed slots tapes.work = tapes := by
  apply MachineTapes.ext_work inputSame.symm _ outBlank.symm
  intro i
  by_cases hi : i ∈ Set.range slots
  · obtain ⟨j, rfl⟩ := hi
    rw [MachineTapes.embed_at, shortCallbackEntry_at]
    by_cases h : j = callbackInputTape k
    · subst j
      rw [ite_eq_left rfl]
      exact packetReady.symm
    · rw [ite_eq_right h]
      exact (scratchReady j h).symm
  · exact MachineTapes.embed_outside _ _ _ hi

/-- The dimensions transcriber and the short query writer are fixed with the circuit family. -/
structure ReadoutBootMachines where
  /-- Work tapes of the connection-description machine. -/
  descriptorCount : ℕ
  /-- The connection-description machine. -/
  descriptor : TM descriptorCount
  /-- Construct the dimensions query from the compact header. -/
  request : RegisterTransform readoutDimensionsRequest

namespace ReadoutBootMachines

/-- Three retained registers precede the two private callback blocks. -/
def count (m : ReadoutBootMachines) : ℕ :=
  3 + (m.request.workCount + 1) + (m.descriptorCount + 1)

/-- The canonical parsed header. -/
def headerSlot (m : ReadoutBootMachines) : Fin m.count := ⟨0, by unfold count; omega⟩

/-- The short query presented to the connection-description machine. -/
def requestSlot (m : ReadoutBootMachines) : Fin m.count := ⟨1, by unfold count; omega⟩

/-- The canonical dimensions word returned by the connection-description machine. -/
def dimensionsSlot (m : ReadoutBootMachines) : Fin m.count := ⟨2, by unfold count; omega⟩

/-- Embed a one-tape header parser onto the header register. -/
def headerSlots (m : ReadoutBootMachines) : Fin 1 ↪ Fin m.count :=
  ⟨fun _ => m.headerSlot, fun _ _ _ => Subsingleton.elim _ _⟩

/-- The request callback reads the saved header and uses the first private block. -/
def requestSlots (m : ReadoutBootMachines) : Fin (m.request.workCount + 2) ↪ Fin m.count :=
  bootCallSlots 3 (by unfold count; omega) m.headerSlot (by change 0 < 3; decide)

private def descriptorStart (m : ReadoutBootMachines) : ℕ := 3 + (m.request.workCount + 1)

/-- The dimensions call reads the short request and uses its separate retained block. -/
def descriptorSlots (m : ReadoutBootMachines) : Fin (m.descriptorCount + 2) ↪ Fin m.count :=
  bootCallSlots m.descriptorStart (by unfold count descriptorStart; omega) m.requestSlot
    (by change 1 < 3 + (m.request.workCount + 1); omega)

/-- The request transform reads from the boot header register. -/
theorem requestSlots_input (m : ReadoutBootMachines) :
    readoutCallRequest m.requestSlots = m.headerSlot := bootCallSlots_input

/-- The description machine reads from the request register. -/
theorem descriptorSlots_input (m : ReadoutBootMachines) :
    readoutCallRequest m.descriptorSlots = m.requestSlot := bootCallSlots_input

private theorem requestSlots_bounds (m : ReadoutBootMachines) (i : Fin (m.request.workCount + 2)) :
    m.requestSlots i = m.headerSlot ∨
      3 ≤ (m.requestSlots i).val ∧ (m.requestSlots i).val < m.descriptorStart :=
  bootCallSlots_bounds i

private theorem descriptorSlots_bounds (m : ReadoutBootMachines)
    (i : Fin (m.descriptorCount + 2)) :
    m.descriptorSlots i = m.requestSlot ∨ m.descriptorStart ≤ (m.descriptorSlots i).val :=
  (bootCallSlots_bounds i).imp id And.left

/-- The destination request register is outside the transform work block. -/
theorem requestSlot_outside (m : ReadoutBootMachines) :
    m.requestSlot ∉ Set.range m.requestSlots := by
  rintro ⟨j, eq⟩
  have placement := m.requestSlots_bounds j
  rw [eq] at placement
  rcases placement with he | hb
  · have hn := congrArg Fin.val he
    exact (by decide : (1 : ℕ) ≠ 0) hn
  · exact (by decide : ¬3 ≤ (1 : ℕ)) hb.1

/-- The dimensions register is outside the request transform work block. -/
theorem dimensionsSlot_outside_request (m : ReadoutBootMachines) :
    m.dimensionsSlot ∉ Set.range m.requestSlots := by
  rintro ⟨j, eq⟩
  obtain he | hb := m.requestSlots_bounds j
  · have hn := congrArg Fin.val (eq.symm.trans he)
    exact (by decide : (2 : ℕ) ≠ 0) hn
  · rw [eq] at hb
    exact (by decide : ¬3 ≤ (2 : ℕ)) hb.1

/-- The dimensions register is outside the descriptor work block. -/
theorem dimensionsSlot_outside_descriptor (m : ReadoutBootMachines) :
    m.dimensionsSlot ∉ Set.range m.descriptorSlots := by
  rintro ⟨j, eq⟩
  obtain he | hb := m.descriptorSlots_bounds j
  · have hn := congrArg Fin.val (eq.symm.trans he)
    exact (by decide : (2 : ℕ) ≠ 1) hn
  · rw [eq] at hb
    change 3 + (m.request.workCount + 1) ≤ 2 at hb
    omega

/-- The header register is outside the descriptor work block. -/
theorem headerSlot_outside_descriptor (m : ReadoutBootMachines) :
    m.headerSlot ∉ Set.range m.descriptorSlots := by
  rintro ⟨j, eq⟩
  obtain he | hb := m.descriptorSlots_bounds j
  · have hn := congrArg Fin.val (eq.symm.trans he)
    exact (by decide : (0 : ℕ) ≠ 1) hn
  · rw [eq] at hb
    change 3 + (m.request.workCount + 1) ≤ 0 at hb
    omega

/-- The descriptor work block is disjoint from the request transform work block. -/
theorem descriptorSlots_outside_request (m : ReadoutBootMachines)
    (i : Fin (m.descriptorCount + 2)) : m.descriptorSlots i ∉ Set.range m.requestSlots := by
  rintro ⟨j, eq⟩
  have request := m.requestSlots_bounds j
  rw [eq] at request
  rcases m.descriptorSlots_bounds i with h | h
  · exact m.requestSlot_outside ⟨j, eq.trans h⟩
  · rcases request with e | r
    · rw [e] at h
      change 3 + (m.request.workCount + 1) ≤ 0 at h
      omega
    · omega

/-- Parse the header, build the dimensions query, then call the descriptor. -/
noncomputable def machine (m : ReadoutBootMachines) : TM m.count :=
  seqTM (embedWorkTM readoutHeaderTM m.headerSlots)
    (seqTM (readoutCallTM m.request.machine m.requestSlots m.requestSlot)
      (readoutCallTM m.descriptor m.descriptorSlots m.dimensionsSlot))

/-- All work tapes begin blank; the long input is already at cell one. -/
def entry (m : ReadoutBootMachines) (word : List Bool) : MachineTapes m.count :=
  ⟨registerWord word, fun _ => parkedBlank, parkedBlank⟩

end ReadoutBootMachines

end RelativizedClasses
