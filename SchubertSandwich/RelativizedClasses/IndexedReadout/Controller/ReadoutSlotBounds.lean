import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutRoundMachine

/-! # Disjoint scratch blocks in the indexed-readout controller -/

namespace RelativizedClasses

/-- A callback uses exactly its short registers and the consecutive scratch block. -/
theorem registerSlots_range_bound {n k : ℕ} {start : ℕ} {fits : start + k ≤ n}
    {input result : Fin n} {unique : input ≠ result}
    {beforeInput : input.val < start} {beforeResult : result.val < start} {slot : Fin n}
    (inUse : slot ∈ Set.range
      (registerSlots start fits input result unique beforeInput beforeResult)) :
    slot = input ∨ slot = result ∨ start ≤ slot.val ∧ slot.val < start + k := by
  obtain ⟨i, rfl⟩ := inUse
  let selected : Fin n := if h : i.val < k then ⟨start + i.val, by omega⟩
    else if i.val = k then input else result
  have equal : registerSlots start fits input result unique beforeInput beforeResult i =
      selected := rfl
  rw [equal]
  unfold selected
  by_cases scratch : i.val < k
  · simp only [scratch, dite_true]
    right
    right
    exact ⟨by omega, by omega⟩
  · simp only [scratch, dite_false]
    split <;> simp

namespace IndexedReadoutMachines

/-- Each tag-transform slot is either designated or in its scratch block. -/
theorem tagSlots_range (m : IndexedReadoutMachines) {i : Fin m.count}
    (used : i ∈ Set.range m.tagSlots) :
    i.val = 0 ∨ i.val = 8 ∨ 11 + m.descriptorTapes ≤ i.val ∧
      i.val < 11 + m.descriptorTapes + m.tag.workCount := by
  obtain q | q | q := registerSlots_range_bound used
  · exact Or.inl (congrArg (fun slot : Fin m.count => slot.val) q)
  · exact Or.inr (Or.inl (congrArg (fun slot : Fin m.count => slot.val) q))
  · exact Or.inr (Or.inr q)

/-- Each payload-transform slot is either designated or in its scratch block. -/
theorem payloadSlots_range (m : IndexedReadoutMachines) {i : Fin m.count}
    (used : i ∈ Set.range m.payloadSlots) :
    i.val = 0 ∨ i.val = 9 ∨ 11 + m.descriptorTapes + m.tag.workCount ≤ i.val ∧
      i.val < 11 + m.descriptorTapes + m.tag.workCount + m.payload.workCount := by
  obtain q | q | q := registerSlots_range_bound used
  · exact Or.inl (congrArg (fun slot : Fin m.count => slot.val) q)
  · exact Or.inr (Or.inl (congrArg (fun slot : Fin m.count => slot.val) q))
  · exact Or.inr (Or.inr q)

/-- Each description slot is either designated or in its scratch block. -/
theorem descriptorSlots_range (m : IndexedReadoutMachines) {i : Fin m.count}
    (used : i ∈ Set.range m.descriptorSlots) :
    i.val = 3 ∨ i.val = 4 ∨ 11 ≤ i.val ∧ i.val < 11 + m.descriptorTapes := by
  obtain q | q | q := registerSlots_range_bound used
  · exact Or.inl (congrArg (fun slot : Fin m.count => slot.val) q)
  · exact Or.inr (Or.inl (congrArg (fun slot : Fin m.count => slot.val) q))
  · exact Or.inr (Or.inr q)

/-- Each update-transform slot is either designated or in its scratch block. -/
theorem updateSlots_range (m : IndexedReadoutMachines) {i : Fin m.count}
    (used : i ∈ Set.range m.updateSlots) :
    i.val = 6 ∨ i.val = 10 ∨
      11 + m.descriptorTapes + m.tag.workCount + m.payload.workCount ≤ i.val := by
  obtain q | q | q := registerSlots_range_bound used
  · exact Or.inl (congrArg (fun slot : Fin m.count => slot.val) q)
  · exact Or.inr (Or.inl (congrArg (fun slot : Fin m.count => slot.val) q))
  · exact Or.inr (Or.inr q.1)

/-- An addressed bit reader uses only its payload and output registers. -/
theorem literalSlots_range (m : IndexedReadoutMachines) {i : Fin m.count}
    (used : i ∈ Set.range m.literalSlots) : i.val = 3 ∨ i.val = 4 := by
  obtain ⟨j, rfl⟩ := used
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The pairing machine uses only its designated sources and destination. -/
theorem pairSlots_range (m : IndexedReadoutMachines) {i : Fin m.count}
    (used : i ∈ Set.range m.pairSlots) : i.val = 0 ∨ i.val = 5 ∨ i.val = 6 := by
  obtain ⟨j, rfl⟩ := used
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- The tag transform reads the current state. -/
@[simp] theorem tagSlots_source (m : IndexedReadoutMachines) :
    m.tagSlots (callbackInputTape m.tag.workCount) = m.stateSlot := by
  unfold tagSlots
  exact registerSlots_input ..

/-- The payload transform reads the current state. -/
@[simp] theorem payloadSlots_source (m : IndexedReadoutMachines) :
    m.payloadSlots (callbackInputTape m.payload.workCount) = m.stateSlot := by
  unfold payloadSlots
  exact registerSlots_input ..

/-- The descriptor reads the query payload. -/
@[simp] theorem descriptorSlots_source (m : IndexedReadoutMachines) :
    m.descriptorSlots (callbackInputTape m.descriptorTapes) = m.payloadSlot := by
  unfold descriptorSlots
  exact registerSlots_input ..

/-- The update transform reads the paired state and reply. -/
@[simp] theorem updateSlots_source (m : IndexedReadoutMachines) :
    m.updateSlots (callbackInputTape m.update.workCount) = m.pairSlot := by
  unfold updateSlots
  exact registerSlots_input ..

end IndexedReadoutMachines

end RelativizedClasses
