import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutRoundBoundary
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutSlotBounds
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutReplyMachine

/-! # The tag, request, and callback in a verified readout round -/

namespace RelativizedClasses

open Complexity Complexity.TM

namespace IndexedReadoutMachines

/-- Index of the parked state register. -/
@[simp] private theorem stateSlot_val (m : IndexedReadoutMachines) : m.stateSlot.val = 0 := rfl
/-- Index of the unary reset capacity register. -/
@[simp]
private theorem capacitySlot_val (m : IndexedReadoutMachines) : m.capacitySlot.val = 1 := rfl
/-- Index of the dispatch tag register. -/
@[simp] private theorem tagSlot_val (m : IndexedReadoutMachines) : m.tagSlot.val = 2 := rfl
/-- Index of the query payload register. -/
@[simp] private theorem payloadSlot_val (m : IndexedReadoutMachines) : m.payloadSlot.val = 3 := rfl
/-- Index of the reply register before rewinding. -/
@[simp] private theorem replySlot_val (m : IndexedReadoutMachines) : m.replySlot.val = 4 := rfl
/-- Index of the parked reply register. -/
@[simp]
private theorem savedReplySlot_val (m : IndexedReadoutMachines) : m.savedReplySlot.val = 5 := rfl
/-- Index of the state-and-reply packet register. -/
@[simp] private theorem pairSlot_val (m : IndexedReadoutMachines) : m.pairSlot.val = 6 := rfl
/-- Index of the successor state register. -/
@[simp] private theorem nextSlot_val (m : IndexedReadoutMachines) : m.nextSlot.val = 7 := rfl

private theorem tag_not_used (m : IndexedReadoutMachines) {i : Fin m.count}
    (notState : i.val ≠ 0) (notResult : i.val ≠ 8)
    (outside : i.val < 11 + m.descriptorTapes ∨
      11 + m.descriptorTapes + m.tag.workCount ≤ i.val) :
    i ∉ Set.range m.tagSlots := fun h => by have := m.tagSlots_range h; omega

private theorem payload_not_used (m : IndexedReadoutMachines) {i : Fin m.count}
    (notState : i.val ≠ 0) (notResult : i.val ≠ 9)
    (outside : i.val < 11 + m.descriptorTapes + m.tag.workCount ∨
      11 + m.descriptorTapes + m.tag.workCount + m.payload.workCount ≤ i.val) :
    i ∉ Set.range m.payloadSlots := fun h => by have := m.payloadSlots_range h; omega

private theorem descriptor_not_used (m : IndexedReadoutMachines) {i : Fin m.count}
    (different : i.val ≠ 3 ∧ i.val ≠ 4)
    (outside : i.val < 11 ∨ 11 + m.descriptorTapes ≤ i.val) :
    i ∉ Set.range m.descriptorSlots := fun h => by have := m.descriptorSlots_range h; omega

private theorem literal_not_used (m : IndexedReadoutMachines) {i : Fin m.count}
    (different : i.val ≠ 3 ∧ i.val ≠ 4) :
    i ∉ Set.range m.literalSlots := fun h => by have := m.literalSlots_range h; omega

/-- The initialization script for the one optional reply uses only compact work packets. -/
theorem queryStage_run (m : IndexedReadoutMachines)
    (word live answer : List Bool) (capacity : ℕ) (large : 3 ≤ capacity)
    (descriptor : m.descriptor.qstart ≠ m.descriptor.qhalt)
    (reply : (readoutAction (live.drop 1)).AnsweredWithin m.descriptor word capacity answer)
    (stateFits : live.length ≤ capacity)
    (tagTime : 1 + m.tag.timeBound.eval live.length ≤ capacity)
    (payloadTime : 1 + m.payload.timeBound.eval live.length ≤ capacity)
    (payloadFits : (packedReadoutPayload live).length + 1 ≤ capacity) :
    ∃ first second last,
      WorkspaceBetween m.tagMachine (m.boundary word live capacity) first word.length
        (3 * capacity + 5) ∧
      WorkspaceBetween m.payloadMachine first second word.length (3 * capacity + 5) ∧
      WorkspaceBetween m.readReply second last word.length (capacity + 2) ∧
      first.Parked ∧ first.Markers ∧ second.Parked ∧ second.Markers ∧
      last.Parked ∧ last.Markers ∧ last.RegistersFit capacity ∧
      last.input = registerWord word ∧ last.output = parkedBlank ∧
      last.work m.stateSlot = registerWord live ∧ last.work m.capacitySlot = regTape capacity ∧
      (last.work m.replySlot).HasOutput answer ∧
      (∀ i, i.val = 5 ∨ i.val = 6 ∨ i.val = 7 ∨ i.val = 10 ∨
        11 + m.descriptorTapes + m.tag.workCount + m.payload.workCount ≤ i.val →
        last.work i = parkedBlank) := by
  let action := readoutAction (live.drop 1)
  let initial := m.boundary word live capacity
  have mPos : 1 ≤ capacity := by omega
  have initialParked := m.boundary_parked word live capacity
  have initialMarkers := m.boundary_markers word live capacity
  have initialFit := m.boundary_fits word live capacity mPos stateFits
  have initialInputBound : initial.input.head ≤ word.length + 1 := by
    change 1 ≤ _
    omega
  have initial_other (i : Fin m.count) (state : i.val ≠ 0) (window : i.val ≠ 1) :
      initial.work i = parkedBlank := by
    exact m.boundary_other word live capacity i
      (fun h => state (by simpa using congrArg (fun j : Fin m.count => j.val) h))
      (fun h => window (by simpa using congrArg (fun j : Fin m.count => j.val) h))
  have tagReady := ready_applyPre m.tag.machine m.tagSlots initial live (by
    rw [tagSlots_source, boundary_state]) (by
      intro i used other
      have reg := m.tagSlots_range used
      rw [tagSlots_source] at other
      exact initial_other i (fun h => other (Fin.ext h)) (by omega))
  have tagOutside : m.tagSlot ∉ Set.range m.tagSlots := by
    exact m.tag_not_used (by simp) (by simp) (by left; simp; omega)
  have tagSize : (packedReadoutTag live).length + 1 ≤ capacity := by
    have upper := List.length_take_le 2 (readoutAction (live.drop 1)).code
    unfold packedReadoutTag
    omega
  obtain ⟨first, tagRun, firstParked, firstMarkers, firstFit, firstInput, firstOutput, saveWord,
    buildTag, keepFirst⟩ :=
    transformRegister_run m.tag m.tagSlots m.tagSlot tagOutside initial word.length capacity
      live initialParked initialMarkers initialFit initialInputBound rfl
      (initial_other m.tagSlot (by simp) (by simp)) tagReady stateFits tagTime tagSize
  rw [tagSlots_source] at saveWord
  have payloadOutside : m.payloadSlot ∉ Set.range m.payloadSlots := by
    exact m.payload_not_used (by simp) (by simp) (by left; simp; omega)
  have unchangedFirst (i : Fin m.count)
      (outside : i ∉ Set.range m.tagSlots) (notTag : i.val ≠ 2) :
      first.work i = initial.work i :=
    keepFirst i outside (fun h => notTag (by simpa using congrArg (fun j : Fin m.count => j.val) h))
  have payloadReady := ready_applyPre m.payload.machine m.payloadSlots first live (by
    rw [payloadSlots_source]
    exact saveWord) (by
      intro i used other
      rw [payloadSlots_source] at other
      have notState : i.val ≠ 0 := fun q => other (Fin.ext q)
      have inScope := m.payloadSlots_range used
      rw [unchangedFirst i (m.tag_not_used notState (by omega) (by omega)) (by omega)]
      exact initial_other i notState (by omega))
  have firstInputBound : first.input.head ≤ word.length + 1 := by rwa [firstInput]
  have payloadBlank : first.work m.payloadSlot = parkedBlank := by
    rw [unchangedFirst _ (by
      exact m.tag_not_used (by simp) (by simp) (by left; simp; omega)) (by simp)]
    exact initial_other _ (by simp) (by simp)
  obtain ⟨second, payloadRun, secondParked, secondMarkers, secondFit, secondInput, secondOutput,
    liveSaved, addressSaved, keepSecond⟩ :=
    transformRegister_run m.payload m.payloadSlots m.payloadSlot payloadOutside first word.length
      capacity live firstParked firstMarkers firstFit firstInputBound firstOutput payloadBlank
      payloadReady stateFits payloadTime payloadFits
  rw [payloadSlots_source] at liveSaved
  have tagSaved : second.work m.tagSlot = registerWord (action.code.take 2) := by
    have off : m.tagSlot ∉ Set.range m.payloadSlots := by
      exact m.payload_not_used (by simp) (by simp) (by left; simp; omega)
    have notPayload : m.tagSlot ≠ m.payloadSlot := by
      intro equal
      have h := congrArg (fun i : Fin m.count => i.val) equal
      simp at h
    rw [keepSecond m.tagSlot off notPayload]
    exact buildTag
  have uncompromised (i : Fin m.count)
      (tagOff : i ∉ Set.range m.tagSlots) (payloadOff : i ∉ Set.range m.payloadSlots)
      (other : i.val ≠ 2) (noPayload : i.val ≠ 3) :
      second.work i = initial.work i :=
    (keepSecond i payloadOff (fun h => noPayload
      (by simpa using congrArg (fun j : Fin m.count => j.val) h))).trans
        (unchangedFirst i tagOff other)
  have replyBlank : second.work m.replySlot = parkedBlank := by
    rw [uncompromised _ (by exact m.tag_not_used (by simp) (by simp) (by left; simp; omega))
      (by exact m.payload_not_used (by simp) (by simp) (by left; simp; omega)) (by simp) (by simp)]
    exact initial_other _ (by simp) (by simp)
  have wellFormed (packet : List Bool) (selected : action = .descriptor packet) :
      ∀ i, second.work (m.descriptorSlots i) = m.descriptor.applyPre packet second.input i := by
    apply ready_applyPre
    · rw [descriptorSlots_source]
      change second.work m.payloadSlot = registerWord (action.code.drop 2) at addressSaved
      rw [addressSaved, selected]
      rfl
    · intro i used notSource
      rw [descriptorSlots_source] at notSource
      have hdesc := m.descriptorSlots_range used
      have notAddr : i.val ≠ 3 := fun q => notSource (Fin.ext q)
      rw [uncompromised i (m.tag_not_used (by omega) (by omega) (by omega))
        (m.payload_not_used (by omega) (by omega) (by omega)) (by omega) notAddr]
      exact initial_other i (by omega) (by omega)
  obtain ⟨last, responseRun, lp, lm, lf, hin, hout, value, keepLast⟩ :=
    m.readReply_run second word answer action capacity large secondParked secondMarkers secondFit
      (secondInput.trans firstInput) secondOutput tagSaved addressSaved replyBlank
      (by apply m.descriptor_not_used <;> simp)
      descriptor wellFormed reply
  have lastState : last.work m.stateSlot = registerWord live := by
    have h := keepLast m.stateSlot (by
      intro equal
      have h := congrArg (fun i : Fin m.count => i.val) equal
      simp at h) (by apply m.descriptor_not_used <;> simp)
      (by apply m.literal_not_used; simp)
    exact h.trans liveSaved
  have lastWindow : last.work m.capacitySlot = regTape capacity := by
    have h := keepLast m.capacitySlot (by
      intro equal
      have h := congrArg (fun i : Fin m.count => i.val) equal
      simp at h) (by apply m.descriptor_not_used <;> simp)
      (by apply m.literal_not_used; simp)
    rw [h, uncompromised _ (by exact m.tag_not_used (by simp) (by simp) (by left; simp; omega))
      (by exact m.payload_not_used (by simp) (by simp) (by left; simp; omega)) (by simp) (by simp)]
    have notState : m.capacitySlot ≠ m.stateSlot := by
      intro equal
      have q := congrArg (fun slot : Fin m.count => slot.val) equal
      simp at q
    simp [initial, boundary, notState]
  refine ⟨first, second, last, tagRun, payloadRun, responseRun, firstParked, firstMarkers,
    secondParked, secondMarkers, lp, lm, lf, hin.trans (secondInput.trans firstInput), hout,
    lastState, lastWindow, value, ?_⟩
  intro i separate
  have different (h : i = m.tagSlot) : False := by
    simp [h] at separate
    omega
  rw [keepLast i different (m.descriptor_not_used (by omega) (by omega))
    (m.literal_not_used (by omega))]
  rw [uncompromised i (m.tag_not_used (by omega) (by omega) (by omega))
    (m.payload_not_used (by omega) (by omega) (by omega)) (by omega) (by omega)]
  exact initial_other i (by omega) (by omega)

end IndexedReadoutMachines

end RelativizedClasses
