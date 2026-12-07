import SchubertSandwich.RelativizedClasses.CircuitIteration.PackedOracleCleanup
import SchubertSandwich.RelativizedClasses.NatOracleWindowTrace
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutSlotBounds

/-! # The exact input, output and space of one packed oracle round -/

namespace RelativizedClasses.CircuitIteration.PackedOracleTransforms

open Complexity Complexity.TM NatOracleMachine

variable {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}

private theorem request_range (op : PackedOracleTransforms query advance) {i : Fin op.tapeCount}
    (h : i ∈ Set.range op.requestSlots) :
    i.val = 0 ∨ i.val = 2 ∨ 6 ≤ i.val ∧ i.val < 6 + op.request.workCount := by
  rcases registerSlots_range_bound h with e | e | e
  · subst i; exact Or.inl rfl
  · subst i; exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr e)

private theorem update_range (op : PackedOracleTransforms query advance) (reply : Bool)
    {i : Fin op.tapeCount} (h : i ∈ Set.range (op.updateSlots reply)) :
    i.val = 0 ∨ i.val = 4 ∨ 6 + op.request.workCount ≤ i.val := by
  rcases registerSlots_range_bound h with e | e | e
  · subst i; exact Or.inl rfl
  · subst i; exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (by
      have left := e.1
      change 6 + op.request.workCount + (if reply then 0 else (op.update true).workCount) ≤
        i.val at left
      omega))

private theorem regNe {op : PackedOracleTransforms query advance}
    {i j : Fin op.tapeCount} (h : i.val ≠ j.val) : i ≠ j :=
  fun eq => h (congrArg Fin.val eq)

/-- The request tape is filled from the unchanged packed frame in the same space window. -/
theorem request_run (op : PackedOracleTransforms query advance) (input word : List Bool)
    (cap : ℕ) (pos : 1 ≤ cap) (wordFit : word.length ≤ cap)
    (timeFit : 1 + op.request.timeBound.eval word.length ≤ cap)
    (queryFit : (query word).length + 1 ≤ cap) :
    let first := op.boundary input word cap
    ∃ last, WorkspaceBetween (transformRegisterTM op.request op.requestSlots op.queryTape)
      first last input.length (3 * cap + 5) ∧
      last.Parked ∧ last.Markers ∧ last.RegistersFit cap ∧
      last.input = registerWord input ∧ last.output = parkedBlank ∧
      last.work op.stateTape = registerWord word ∧ last.work op.queryTape = registerWord (query
        word) ∧
      (∀ i, i ∉ Set.range op.requestSlots → i ≠ op.queryTape → last.work i = first.work i) := by
  intro first
  have outside : op.queryTape ∉ Set.range op.requestSlots := by
    intro h
    have hc := op.request_range h
    change 3 = 0 ∨ 3 = 2 ∨ 6 ≤ 3 ∧ 3 < _ at hc
    omega
  have hslots : op.requestSlots (callbackInputTape op.request.workCount) = op.stateTape := by
    simp [requestSlots]
  have unused (i : Fin op.tapeCount) (hi : i ∈ Set.range op.requestSlots)
      (hne : i ≠ op.stateTape) : first.work i = parkedBlank := by
    have hc := op.request_range hi
    have hcap : i ≠ op.capacityTape := by
      intro eq
      subst i
      change 1 = 0 ∨ 1 = 2 ∨ 6 ≤ 1 ∧ 1 < _ at hc
      omega
    exact op.boundary_blank input word cap i hne hcap
  have ready := ready_applyPre op.request.machine op.requestSlots first word
    (by rw [hslots]; simp [first, boundary]) (by simpa only [hslots] using unused)
  rw [← hslots]
  exact transformRegister_run op.request op.requestSlots op.queryTape outside first input.length
    cap word (op.boundary_markers input word cap).1 (op.boundary_markers input word cap).2
    (op.boundary_fits input word pos wordFit) (by change 1 ≤ _; omega) rfl
    (op.boundary_blank input word cap _ (regNe (by change 3 ≠ 0; decide))
      (regNe (by change 3 ≠ 1; decide)))
    ready wordFit timeFit queryFit

/-- Once the query word is ready, either continuation computes the next word and clears scratch. -/
theorem continuation_run (op : PackedOracleTransforms query advance) (input word : List Bool)
    (cap : ℕ) (pos : 1 ≤ cap) (wordFit : word.length ≤ cap)
    (first : MachineTapes op.tapeCount) (parked : first.Parked) (markers : first.Markers)
    (fits : first.RegistersFit cap) (hin : first.input = registerWord input)
    (hout : first.output = parkedBlank) (stored : first.work op.stateTape = registerWord word)
    (keep : ∀ i, i ∉ Set.range op.requestSlots → i ≠ op.queryTape →
      first.work i = (op.boundary input word cap).work i)
    (reply : Bool) (timeFit : 1 + (op.update reply).timeBound.eval word.length ≤ cap)
    (nextFit : (advance reply word).length + 1 ≤ cap) :
    WorkspaceBetween (op.continuation reply) first (op.boundary input (advance reply word) cap)
      input.length (op.roundSpace cap) := by
  have slots : (op.updateSlots reply) (callbackInputTape (op.update reply).workCount) =
      op.stateTape := by simp [updateSlots]
  have offRequest (i : Fin op.tapeCount) (hi : i ∈ Set.range (op.updateSlots reply))
      (hne : i ≠ op.stateTape) : i ∉ Set.range op.requestSlots := by
    intro hr
    have r := op.request_range hr
    have u := op.update_range reply hi
    have n₀ : i.val ≠ 0 := fun h => hne (Fin.ext h)
    omega
  have untouched (i : Fin op.tapeCount) (hi : i ∈ Set.range (op.updateSlots reply))
      (hne : i ≠ op.stateTape) : first.work i = parkedBlank := by
    have h := op.update_range reply hi
    have n₀ : i.val ≠ 0 := fun h => hne (Fin.ext h)
    rw [keep i (offRequest i hi hne) (regNe (by change i.val ≠ 3; omega))]
    exact op.boundary_blank input word cap i hne (regNe (by change i.val ≠ 1; omega))
  have outside : op.nextTape ∉ Set.range (op.updateSlots reply) := by
    intro h
    have := op.update_range reply h
    change 5 = 0 ∨ 5 = 4 ∨ 6 + op.request.workCount ≤ 5 at this
    omega
  have nextBlank : first.work op.nextTape = parkedBlank := by
    rw [keep _ (by
      intro h
      have := op.request_range h
      change 5 = 0 ∨ 5 = 2 ∨ 6 ≤ 5 ∧ 5 < _ at this
      omega) (regNe (by change 5 ≠ 3; decide))]
    exact op.boundary_blank input word cap _ (regNe (by change 5 ≠ 0; decide))
      (regNe (by change 5 ≠ 1; decide))
  have ready := ready_applyPre (op.update reply).machine (op.updateSlots reply) first word
    (by rwa [slots]) (by simpa only [slots] using untouched)
  have hhead : first.input.head ≤ input.length + 1 := by rw [hin]; change 1 ≤ _; omega
  obtain ⟨last, run, kp, km, kf, ki, ko, _, next, leftover⟩ := transformRegister_run
    (op.update reply) (op.updateSlots reply) op.nextTape outside first input.length cap word
    parked markers fits hhead hout nextBlank ready wordFit timeFit nextFit
  have capacity : last.work op.capacityTape = regTape cap := by
    rw [leftover _ (by
      intro h
      have := op.update_range reply h
      change 1 = 0 ∨ 1 = 4 ∨ 6 + op.request.workCount ≤ 1 at this
      omega) (regNe (by change 1 ≠ 5; decide))]
    rw [keep _ (by
      intro h
      have := op.request_range h
      change 1 = 0 ∨ 1 = 2 ∨ 6 ≤ 1 ∧ 1 < _ at this
      omega) (regNe (by change 1 ≠ 3; decide))]
    have different : op.capacityTape ≠ op.stateTape := regNe (by change 1 ≠ 0; decide)
    simp [boundary, different]
  have reset := op.cleanup_run last input (advance reply word) cap pos kp km kf
    (ki.trans hin) ko capacity next nextFit
  have moderate : 3 * cap + 5 ≤ op.roundSpace cap := by unfold roundSpace; nlinarith
  exact (run.mono moderate).seq_parked (by omega) (markers.cfg _) kp reset

end RelativizedClasses.CircuitIteration.PackedOracleTransforms
