import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.RoundCapacity
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.WorkspaceLoop

/-! # The parked readout loop evaluates a designated output wire -/

namespace RelativizedClasses

open Complexity Complexity.TM CircuitIteration

/-- The machine evaluating one designated wire from prepared compact work registers. -/
noncomputable def IndexedReadoutMachines.loop (m : IndexedReadoutMachines) : TM m.count :=
  parkedLoopTM m.round m.stateSlot

/-- Given the compact initial frame and reset counter, depth-first evaluation halts at the
correct bit without accumulating workspace over its arbitrarily many rounds. -/
theorem IndexedReadoutMachines.loop_run (m : IndexedReadoutMachines)
    (callbackConstant capacity : ℕ) (desc : m.descriptor.qstart ≠ m.descriptor.qhalt)
    (circuit : ParallelBitCircuit) (shape : List Bool) (index : Fin circuit.resultCount)
    (literals : Fin circuit.literalCount → Bool)
    (descriptions : ∀ query : ParallelDescriptionQuery circuit,
      TranscribesWithin m.descriptor (pair shape query.code) query.answer
        (callbackConstant * circuit.addressSpace shape.length))
    (positive : 3 ≤ capacity)
    (describerFits : (callbackConstant + 13) * circuit.addressSpace shape.length ≤ capacity)
    (linear : 200 * readoutWorkspaceScale circuit shape + 1 ≤ capacity)
    (tagTime : ∀ width ≤ 200 * readoutWorkspaceScale circuit shape,
      1 + m.tag.timeBound.eval width ≤ capacity)
    (payloadTime : ∀ width ≤ 200 * readoutWorkspaceScale circuit shape,
      1 + m.payload.timeBound.eval width ≤ capacity)
    (updateTime : ∀ width ≤ 200 * readoutWorkspaceScale circuit shape,
      1 + m.update.timeBound.eval width ≤ capacity) :
    let input := indexedReadRequest shape index.val (List.ofFn literals)
    let first := initialPackedReadoutFrame (pair (pair shape index.val.bits) circuit.dimensions)
    let entry := (m.boundary input first capacity).atState m.loop.qstart
    (∀ cfg, m.loop.reaches entry cfg → cfg.WithinDecisionSpace input.length
      (m.roundSpace capacity + 2)) ∧
    ∃ cfg, m.loop.reaches entry cfg ∧ m.loop.halted cfg ∧
      cfg.output.cells 1 = Γ.ofBool (circuit.eval literals index) := by
  let first : ParallelReadState circuit.width :=
    .read circuit.depth (Fin.castLE circuit.resultCount_le index) []
  let input := indexedReadRequest shape index.val (List.ofFn literals)
  let environment := readoutEnvironment circuit shape index.val
  obtain ⟨tail, chain, final, fits⟩ := indexedReadout_execution circuit shape literals index
  let states := first :: tail
  have tailPos : 0 < tail.length := by
    cases tail with
    | nil =>
      change first = .ret (circuit.eval literals index) [] at final
      simp [first] at final
    | cons => simp
  let last := tail.length - 1
  let state (j : ℕ) := states[j]?.getD first
  let frame (j : ℕ) := packedReadoutFrame environment (state j)
  let boundary (j : ℕ) := m.boundary input (frame j) capacity
  have lengths : states.length = tail.length + 1 := rfl
  have lastRound : last + 1 = tail.length := by omega
  have atOffset (j : ℕ) (fit : j < states.length) : state j = states[j] := by
    simp only [state, List.getElem?_eq_getElem fit, Option.getD_some]
  have firstState : state 0 = first := rfl
  have endState : state (last + 1) = .ret (circuit.eval literals index) [] := by
    have lastFit : last + 1 < states.length := by omega
    rw [atOffset _ lastFit]
    change states.getLast (List.cons_ne_nil _ _) = _ at final
    rw [List.getLast_eq_getElem] at final
    have offset : states.length - 1 = last + 1 := by omega
    simp only [offset] at final
    exact final
  have adj (j : ℕ) (bound : j ≤ last) :
      circuit.readStep literals (state j) = some (state (j + 1)) := by
    have atNext : j + 1 < states.length := by omega
    rw [atOffset j (by omega), atOffset (j + 1) atNext]
    rw [List.isChain_iff_getElem] at chain
    exact (chain j atNext).1
  have inRun (j : ℕ) (bound : j ≤ last + 1) : state j ∈ states := by
    rw [atOffset j (by omega)]
    exact List.getElem_mem _
  have lengthFit (j : ℕ) (bound : j ≤ last + 1) :
      (state j).code.length ≤ 12 * readoutWorkspaceScale circuit shape := by
    have h := (fits (state j) (inRun j bound)).2
    simpa only [readoutWorkspaceScale, Nat.mul_assoc] using h
  have frameFits (j : ℕ) (bound : j ≤ last + 1) : (frame j).length ≤ capacity := by
    have mass := readoutLoopWord_length_le circuit shape index (state j) (lengthFit j bound)
    change (packedReadoutFrame (readoutEnvironment circuit shape index.val) (state j)).length ≤
      capacity
    omega
  have rounds (j : ℕ) (bound : j ≤ last) :
      WorkspaceBetween m.round (boundary j) (boundary (j + 1)) input.length
        (m.roundSpace capacity) :=
    m.canonicalRound_run callbackConstant capacity desc circuit shape index literals
      (state j) (state (j + 1)) (fits (state j) (inRun j (by omega))).1
      (lengthFit j (by omega)) (lengthFit (j + 1) (by omega)) (adj j bound)
      descriptions positive describerFits linear tagTime payloadTime updateTime
  have hold (j : ℕ) (bound : j < last) :
      ((boundary (j + 1)).work m.stateSlot).read ≠ Γ.one := by
    have nextActive : ∀ b, state (j + 1) ≠ .ret b [] := by
      intro b stopper
      have just := adj (j + 1) (by omega)
      rw [stopper] at just
      simp [ParallelBitCircuit.readStep] at just
    change ((m.boundary input (frame (j + 1)) capacity).work m.stateSlot).read ≠ _
    rw [boundary_state]
    unfold frame
    rw [packedReadoutFrame_active _ _ nextActive]
    exact (by decide : Γ.zero ≠ Γ.one)
  have lastWord : frame (last + 1) = [true, circuit.eval literals index] := by
    unfold frame
    rw [endState, packedReadoutFrame_final]
  have lastRegister : (boundary (last + 1)).work m.stateSlot =
      registerWord [true, circuit.eval literals index] := by
    change (m.boundary input (frame (last + 1)) capacity).work m.stateSlot = _
    rw [boundary_state, lastWord]
  have sign : ((boundary (last + 1)).work m.stateSlot).read = Γ.one := by
    rw [lastRegister]
    rfl
  have flagAtOne : ((boundary (last + 1)).work m.stateSlot).head = 1 := by
    rw [lastRegister]
    rfl
  have verdict : ((boundary (last + 1)).work m.stateSlot).cells 2 =
      Γ.ofBool (circuit.eval literals index) := by
    rw [lastRegister]
    rfl
  have good := parkedLoop_workspace m.round m.stateSlot (registerWord input) parkedBlank
    (fun j => (boundary j).work) input.length (m.roundSpace capacity) last
    (registerWord_parked input) (registerWord_parked []) rfl
    (fun j _ => (m.boundary_parked input (frame j) capacity).2.1)
    (fun j bound => by
      have here := MachineTapes.within (tapes := boundary j) m.round.qstart
        (m.boundary_fits input (frame j) capacity (by omega) (frameFits j bound))
        (inputLength := input.length) (by change 1 ≤ _; omega) rfl
      exact decisionWindow_mono here ((by omega : capacity ≤ 3 * capacity + 5).trans
        (m.roundSpace_contains capacity)))
    (fun j bound => by
      have h := rounds j bound
      obtain ⟨time, path⟩ := h.2
      exact ⟨time, path, h.1⟩)
    hold (circuit.eval literals index) sign flagAtOne verdict
  have startWord : frame 0 =
      initialPackedReadoutFrame (pair (pair shape index.val.bits) circuit.dimensions) := by
    unfold frame
    rw [firstState, initialPackedReadoutFrame_exact]
  change (∀ cfg, m.loop.reaches ((boundary 0).atState m.loop.qstart) cfg →
      cfg.WithinDecisionSpace input.length (m.roundSpace capacity + 2)) ∧
    ∃ cfg, m.loop.reaches ((boundary 0).atState m.loop.qstart) cfg ∧ m.loop.halted cfg ∧
      cfg.output.cells 1 = Γ.ofBool (circuit.eval literals index) at good
  unfold boundary at good
  rw [startWord] at good
  exact good

end RelativizedClasses
