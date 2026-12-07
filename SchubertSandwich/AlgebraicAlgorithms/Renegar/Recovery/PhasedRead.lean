import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.PhasedWorker

/-! # Each uniform phase executes the same circuit as ordinary schedule composition -/

namespace RelativizedClasses

/-- Within a phase, the first layer copies the circuit's literals and later layers execute its gates
inside the circuit width. -/
theorem recoveryWorkerGate_at {workers : ℕ → LayerSchedule} {count r : ℕ} (hr : r < count)
    {step : ℕ} (hStep : step ≤ (workers r).depth) (wire : ℕ) :
    recoveryWorkerGate workers count (recoveryPhaseStart (recoveryWorkerDepth workers) r +
      step) wire =
      if step = 0 then
        if wire < (workers r).literalCount then AddressedGate.copy wire else .constant false
      else if wire < (workers r).width then
        (((workers r).gate (step - 1) wire).restrict (workers r).width).atOffset 0 else
          .constant false := by
  let dep := recoveryWorkerDepth workers
  have hLow : recoveryPhaseStart dep r ≤ recoveryPhaseStart dep r + step := Nat.le_add_right _ _
  have hHigh : recoveryPhaseStart dep r + step < recoveryPhaseStart dep (r + 1) := by
    rw [recoveryPhaseStart_succ]
    exact Nat.add_lt_add_left (Nat.lt_succ_of_le hStep) _
  have hIdx : recoveryPhaseIndex (recoveryWorkerDepth workers) count
      (recoveryPhaseStart (recoveryWorkerDepth workers) r + step) = r :=
    recoveryPhaseIndex_eq dep hr hLow hHigh
  let selected (j : ℕ) : AddressedGate :=
    let offset := recoveryPhaseStart dep r + step - recoveryPhaseStart dep j
    let P := workers j
    if offset = 0 then
      if wire < P.literalCount then .copy wire else .constant false
    else if wire < P.width then ((P.gate (offset - 1) wire).restrict P.width).atOffset 0
    else .constant false
  change selected (recoveryPhaseIndex (recoveryWorkerDepth workers) count
    (recoveryPhaseStart (recoveryWorkerDepth workers) r + step)) = _
  rw [hIdx]
  simp only [selected, Nat.add_sub_cancel_left]

/-- At an active phase boundary the combined schedule gives the exact evaluation of that phase's
circuit on its incoming registers. -/
theorem recoveryWorkerSchedule_phase {workers : ℕ → LayerSchedule} {count literals results
    width : ℕ}
    (hLit : literals ≤ width) (hRes : results ≤ width)
    {stage : ℕ} (hStage : stage < count) (hWidth : (workers stage).width ≤ width)
    (input : Fin literals → Bool) :
    let W := recoveryWorkerSchedule workers count literals results width hLit hRes
    let P := workers stage
    let start := recoveryPhaseStart (recoveryWorkerDepth workers) stage
    let args : Fin P.literalCount → Bool := fun i => W.contents input start i.val
    ∀ step ≤ P.depth, W.contents input (start + 1 + step) = P.contents args step := by
  intro W P start args step
  have hEnd : start + (P.depth + 1) ≤ W.depth := by
    change start + (P.depth + 1) ≤ recoveryPhaseStart (recoveryWorkerDepth workers) count
    rw [← show recoveryPhaseStart (recoveryWorkerDepth workers) (stage + 1) = start +
      (P.depth + 1) from
      recoveryPhaseStart_succ _ _]
    exact (recoveryPhaseStart_strictMono _).monotone (Nat.succ_le_of_lt hStage)
  induction step with
  | zero =>
    intro _
    funext wire
    change (if start < W.depth ∧ wire < W.width then
      (W.gate start wire).eval (W.contents input start) else false) =
        (if h : wire < P.literalCount then args ⟨wire, h⟩ else false)
    have hDep : start < W.depth := by omega
    have hGate : W.gate start wire =
        if wire < P.literalCount then .copy wire else .constant false := by
      have h := recoveryWorkerGate_at (workers := workers) hStage (step := 0) (Nat.zero_le _) wire
      change recoveryWorkerGate workers count start wire = _
      simpa using h
    by_cases hw : wire < P.literalCount
    · have hw' : wire < W.width := hw.trans_le (P.literalCount_le.trans hWidth)
      rw [ite_eq_left ⟨hDep, hw'⟩, hGate, ite_eq_left hw, dite_eq_left hw, AddressedGate.eval]
    · rw [dite_eq_right hw, hGate, ite_eq_right hw, AddressedGate.eval, ite_self]
  | succ step ih =>
    intro hStep
    have hDep : step < P.depth := hStep
    have hGlobal : start + 1 + step < W.depth := by omega
    have hGate (wire : ℕ) : W.gate (start + 1 + step) wire =
        if wire < P.width then ((P.gate step wire).restrict P.width).atOffset 0 else .constant
          false := by
      have he := recoveryWorkerGate_at (workers := workers) hStage (step := step + 1) hStep wire
      change recoveryWorkerGate workers count (start + (step + 1)) wire = _ at he
      rw [show start + (step + 1) = start + 1 + step by omega] at he
      change recoveryWorkerGate workers count (start + 1 + step) wire = _
      simpa only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] using he
    funext wire
    change (if start + 1 + step < W.depth ∧ wire < W.width then
      (W.gate (start + 1 + step) wire).eval (W.contents input (start + 1 + step)) else false) =
      (if step < P.depth ∧ wire < P.width then (P.gate step wire).eval (P.contents args
        step) else false)
    rw [ih (Nat.le_of_lt hDep), hGate]
    by_cases hw : wire < P.width
    · have hw' : wire < W.width := hw.trans_le hWidth
      rw [ite_eq_left (show start + 1 + step < W.depth ∧ wire < W.width from ⟨hGlobal, hw'⟩),
        ite_eq_left hw,
        ite_eq_left (show step < P.depth ∧ wire < P.width from ⟨hDep, hw⟩),
          ParallelBitGate.eval_atOffset]
      simp only [Nat.zero_add]
      rw [AddressedGate.eval_restrict]
      congr 1
      funext i
      by_cases hi : i < P.width
      · rw [dite_eq_left hi]
      · rw [dite_eq_right hi, contents_zero_outside P args step i hi]
    · rw [ite_eq_right (fun h : step < P.depth ∧ wire < P.width => hw h.2), ite_eq_right hw,
      AddressedGate.eval, ite_self]

end RelativizedClasses
