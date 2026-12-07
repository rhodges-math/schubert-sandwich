import SchubertSandwich.RelativizedClasses.CircuitIteration.PackedOracleRound
import SchubertSandwich.RelativizedClasses.IndexedReadout.Controller.ReadoutRoundBoundary
import Mathlib.Tactic.Linarith

/-! # Restore the reusable frame after a packed oracle round -/

namespace RelativizedClasses.CircuitIteration.PackedOracleTransforms

open Complexity Complexity.TM

variable {query : List Bool → List Bool} {advance : Bool → List Bool → List Bool}

/-- A workspace window large enough for either transform and the register cleanup. -/
def roundSpace (op : PackedOracleTransforms query advance) (cap : ℕ) : ℕ :=
  (5 * op.tapeCount + 40) * (cap + 5)

private theorem tapeNe {op : PackedOracleTransforms query advance} {i j : Fin op.tapeCount}
    (h : i.val ≠ j.val) : i ≠ j := fun eq => h (congrArg Fin.val eq)

/-- The scratch layout is blank outside its state and capacity registers. -/
theorem boundary_blank (op : PackedOracleTransforms query advance) (input word : List Bool)
    (cap : ℕ) (i : Fin op.tapeCount) (state : i ≠ op.stateTape) (capacity : i ≠ op.capacityTape) :
    (op.boundary input word cap).work i = parkedBlank := by simp [boundary, state, capacity]

/-- Every tape in the reusable frame is parked and has its left marker. -/
theorem boundary_markers (op : PackedOracleTransforms query advance) (input word : List Bool)
    (cap : ℕ) : (op.boundary input word cap).Parked ∧ (op.boundary input word cap).Markers := by
  refine ⟨⟨registerWord_parked _, ?_, registerWord_parked []⟩,
    ⟨registerWord_invariant _, ?_, registerWord_invariant []⟩⟩
  all_goals
    intro i
    dsimp only [boundary]
    split
    · first | exact registerWord_parked _ | exact registerWord_invariant _
    · split
      · first | exact parked_regTape _ | exact startInvariant_regTape _
      · first | exact registerWord_parked [] | exact registerWord_invariant []

/-- The unary capacity bounds each work head and all nonblank work cells. -/
theorem boundary_fits (op : PackedOracleTransforms query advance) (input word : List Bool)
    {cap : ℕ} (pos : 1 ≤ cap) (len : word.length ≤ cap) :
    (op.boundary input word cap).RegistersFit cap := by
  intro i
  by_cases si : i = op.stateTape
  · simp only [boundary, si, ite_true]
    exact ⟨pos, fun j h => registerWord_blank_after j (by omega)⟩
  by_cases ci : i = op.capacityTape
  · simp only [boundary, ci, ite_true, ← registerWord_replicate_true]
    exact ⟨pos, fun j h => registerWord_blank_after j (by simpa)⟩
  rw [op.boundary_blank input word cap i si ci]
  exact ⟨pos, fun j h => registerWord_blank_after (word := []) j (by simp; omega)⟩

private theorem resetBudget (op : PackedOracleTransforms query advance) (cap count : ℕ)
    (h : count ≤ op.tapeCount) :
    cap + (count * (cap + 4) + cap * 4 + 8 + 1 + (count * (cap + 4) + 1)) ≤ op.roundSpace cap := by
  have := Nat.mul_le_mul_right (cap + 4) h
  unfold roundSpace
  nlinarith

/-- Reset all dirty work tapes, move the successor into the packed register, and reset its
former source, with a workspace bound independent of the number of rounds. -/
theorem cleanup_run (op : PackedOracleTransforms query advance) (first : MachineTapes op.tapeCount)
    (input word : List Bool) (cap : ℕ) (pos : 1 ≤ cap)
    (parked : first.Parked) (markers : first.Markers) (fits : first.RegistersFit cap)
    (hin : first.input = registerWord input) (hout : first.output = parkedBlank)
    (capacity : first.work op.capacityTape = regTape cap)
    (next : first.work op.nextTape = registerWord word) (wordFit : word.length + 1 ≤ cap) :
    WorkspaceBetween op.cleanup first (op.boundary input word cap) input.length
      (op.roundSpace cap) := by
  have sc : op.stateTape ≠ op.capacityTape := tapeNe (by change 0 ≠ 1; decide)
  have sn : op.stateTape ≠ op.nextTape := tapeNe (by change 0 ≠ 5; decide)
  have cn : op.capacityTape ≠ op.nextTape := tapeNe (by change 1 ≠ 5; decide)
  have mem (i : Fin op.tapeCount) : i ∈ op.cleanupTargets ↔
      i ≠ op.capacityTape ∧ i ≠ op.nextTape := by simp [cleanupTargets]
  have hcap : op.capacityTape ∉ op.cleanupTargets := by simp [mem]
  have hnext : op.nextTape ∉ op.cleanupTargets := by simp [mem]
  have hstate : op.stateTape ∈ op.cleanupTargets := (mem _).mpr ⟨sc, sn⟩
  have hnodup : op.cleanupTargets.Nodup := (List.nodup_finRange _).filter _
  have hlen : op.cleanupTargets.length ≤ op.tapeCount := by
    unfold cleanupTargets
    simpa only [List.length_finRange] using List.length_filter_le _ (List.finRange op.tapeCount)
  have inputFit : first.input.head ≤ input.length + 1 := by rw [hin]; change 1 ≤ _; omega
  have outputOne : first.output.head = 1 := by rw [hout]; rfl
  let wiped : MachineTapes op.tapeCount :=
    { first with work := fun i => if i ∈ op.cleanupTargets then parkedBlank else first.work i }
  have reset := resetTapesTM_between first op.cleanupTargets hnodup op.capacityTape hcap
    input.length cap markers.1 parked.1 hout capacity
    (fun i _ => markers.2.1 i) (fun i _ _ => parked.2.1 i) (fun i _ => fits i)
    (MachineTapes.within _ fits inputFit outputOne)
  have wp : wiped.Parked := by
    refine ⟨parked.1, fun i => ?_, parked.2.2⟩
    dsimp only [wiped]
    split
    · exact registerWord_parked []
    · exact parked.2.1 i
  have wm : wiped.Markers := by
    refine ⟨markers.1, fun i => ?_, markers.2.2⟩
    dsimp only [wiped]
    split
    · exact registerWord_invariant []
    · exact markers.2.1 i
  have wf : wiped.RegistersFit cap := by
    intro i
    dsimp only [wiped]
    split
    · exact ⟨pos, fun j h => registerWord_blank_after (word := []) j (by simp; omega)⟩
    · exact fits i
  have wNext : wiped.work op.nextTape = registerWord word := by
    simpa only [wiped, ite_eq_right hnext] using next
  have wCap : wiped.work op.capacityTape = regTape cap := by
    simpa only [wiped, ite_eq_right hcap] using capacity
  have wState : wiped.work op.stateTape = parkedBlank := ite_eq_left hstate
  have copy := copyToVirtualInputTM_between sn.symm wiped word input.length cap
    wp (by rw [wNext]; rfl) (wNext ▸ registerWord_output word) wState
    (MachineTapes.within _ wf inputFit outputOne)
  let move := (wiped.setWork op.stateTape (registerWord word)).setWork op.nextTape
    ⟨word.length + 1, (wiped.work op.nextTape).cells⟩
  have mp : move.Parked :=
    (wiped.setWork op.stateTape (registerWord word)).setWork_parked
      (wiped.setWork_parked wp (registerWord_parked word))
      ⟨by change 1 ≤ word.length + 1; omega, (wp.2.1 op.nextTape).2⟩
  have mm : move.Markers :=
    (wm.setWork op.stateTape _ (registerWord_invariant _)).setWork op.nextTape _ (wm.2.1 _)
  have mf : move.RegistersFit cap :=
    (wf.setWork op.stateTape _ pos (fun j h => registerWord_blank_after (word := word) j
      (by omega))).setWork op.nextTape _ wordFit (wf op.nextTape).2
  have mCap : move.work op.capacityTape = regTape cap := by
    simp only [move, MachineTapes.setWork_elsewhere _ cn _, MachineTapes.setWork_elsewhere _
      sc.symm _,
      wCap]
  have last := resetTapesTM_between move [op.nextTape] (List.nodup_singleton _) op.capacityTape
    (by simp [cn]) input.length cap mm.1 mp.1 hout mCap (fun i _ => mm.2.1 i)
    (fun i _ _ => mp.2.1 i) (fun i _ => mf i) (MachineTapes.within _ mf inputFit outputOne)
  let endTapes : MachineTapes op.tapeCount :=
    { move with work := fun i => if i ∈ [op.nextTape] then parkedBlank else move.work i }
  have endEq : endTapes = op.boundary input word cap := by
    refine MachineTapes.ext_work hin ?_ hout
    intro i
    by_cases n : i = op.nextTape
    · subst i
      simp [endTapes, boundary, sn.symm, cn.symm]
    · change (if i ∈ [op.nextTape] then parkedBlank else move.work i) = _
      rw [ite_eq_right (by simpa only [List.mem_singleton] using n)]
      change ((wiped.setWork op.stateTape (registerWord word)).setWork op.nextTape _).work i = _
      rw [MachineTapes.setWork_elsewhere _ n _]
      by_cases s : i = op.stateTape
      · subst i
        rw [MachineTapes.setWork_at]
        simp [boundary]
      · rw [MachineTapes.setWork_elsewhere _ s _]
        change (if i ∈ op.cleanupTargets then parkedBlank else first.work i) = _
        by_cases c : i = op.capacityTape
        · subst i
          rw [ite_eq_right hcap, capacity]
          simp [boundary, sc.symm]
        · rw [ite_eq_left ((mem _).mpr ⟨c, n⟩)]
          exact (op.boundary_blank input word cap i s c).symm
  change WorkspaceBetween _ move endTapes _ _ at last
  rw [endEq] at last
  have size : 1 ≤ op.tapeCount := by unfold tapeCount; omega
  have positive : 1 ≤ op.roundSpace cap := by
    have here : 0 < op.roundSpace cap := by unfold roundSpace; positivity
    exact here
  have copying : cap + (2 * word.length + 5) ≤ op.roundSpace cap := by
    unfold roundSpace
    nlinarith
  exact (reset.mono (op.resetBudget cap _ hlen)).seq_parked positive (markers.cfg _) wp
    ((copy.mono copying).seq_parked positive (wm.cfg _) mp
      (last.mono (op.resetBudget cap 1 size)))

end RelativizedClasses.CircuitIteration.PackedOracleTransforms
