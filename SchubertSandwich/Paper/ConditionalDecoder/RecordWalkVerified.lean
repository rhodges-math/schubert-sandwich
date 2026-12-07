import SchubertSandwich.Paper.ConditionalDecoder.RecordWalkWidth
import SchubertSandwich.Paper.ConditionalDecoder.RecordWalkRound
import SchubertSandwich.Paper.ConditionalDecoder.TargetRecordScan

/-! # The packed walk returns the start and list position of the containing block -/

namespace Sandwich

open Complexity LinearProgramming

private theorem loopN_unchanged {α : Type*} (step : ℕ → α → α) (state : α)
    (h : ∀ i, step i state = state) (count : ℕ) :
    loopN step count state = state := by
  induction count with
  | zero => rfl
  | succ count ih => rw [loopN_succ, ih, h]

private theorem loopN_first {α : Type*} (step : ℕ → α → α) (state : α) (offset fuel : ℕ) :
    loopN (fun i => step (offset + i)) (fuel + 1) state =
      loopN (fun i => step (offset + 1 + i)) fuel (step offset state) := by
  induction fuel with
  | zero => rw [loopN_succ, loopN_zero, loopN_zero, Nat.add_zero]
  | succ fuel ih =>
    calc
      _ = step (offset + (fuel + 1)) (loopN (fun i => step (offset + i)) (fuel + 1) state) := rfl
      _ = step (offset + 1 + fuel)
          (loopN (fun i => step (offset + 1 + i)) fuel (step offset state)) := by
        rw [ih, show offset + (fuel + 1) = offset + 1 + fuel by omega]
      _ = _ := rfl

private theorem walkStep_fits {d L r R : ℕ} (hd : 2 ≤ d) (m : Fin d → ℕ)
    (state : RecordWalkState) {rec : ℕ} (hrec : rec ≤ R)
    (hfit : state.start ≤ L + 1 ∧ state.record ≤ R) :
    let next := targetRecordWalkStep L r m rec state
    next.start ≤ L + 1 ∧ next.record ≤ R := by
  unfold targetRecordWalkStep
  split
  · exact hfit
  · rename_i hstop
    have hstate : state.start ≤ L := Nat.le_of_not_gt (fun h => hstop (Or.inr h))
    dsimp only
    split
    · exact ⟨hfit.1, hrec⟩
    · have hstep := (targetAdvance_valid (L := L) (s := state.start)
        (g := targetScoreGap m state.start) (by omega : 0 < d)).2
      change state.start + targetAdvanceLength d L state.start (targetScoreGap m state.start)
        ≤ L + 1 ∧ rec ≤ R
      exact ⟨by omega, hrec⟩

private theorem numericWalk_eq_scan {d : ℕ} (L r : ℕ) (m : Fin d → ℕ)
    (fuel s offset previous : ℕ) :
    let final := loopN (fun i => targetRecordWalkStep L r m (offset + i)) fuel ⟨false, s, previous⟩
    (if final.found then some (final.start, final.record) else none) =
      targetRecordScan L m r fuel s offset := by
  induction fuel generalizing s offset previous with
  | zero => rfl
  | succ fuel ih =>
    dsimp only
    rw [loopN_first]
    by_cases hlast : L < s
    · have hf i : targetRecordWalkStep L r m (offset + 1 + i) ⟨false, s, previous⟩ =
          ⟨false, s, previous⟩ := by
        simp [targetRecordWalkStep, hlast]
      rw [show targetRecordWalkStep L r m offset ⟨false, s, previous⟩ = ⟨false, s, previous⟩ from
        by simp [targetRecordWalkStep, hlast], loopN_unchanged _ _ hf, targetRecordScan.eq_2,
        ite_eq_left hlast]
      rfl
    · let nxt := s + targetAdvanceLength d L s (targetScoreGap m s)
      by_cases hmatch : s ≤ r ∧ r < nxt
      · have hdone : targetRecordWalkStep L r m offset ⟨false, s, previous⟩ = ⟨true, s,
          offset⟩ := by
          simp only [targetRecordWalkStep, Bool.false_eq_true, false_or, ite_eq_right hlast]
          exact ite_eq_left hmatch
        have hf i : targetRecordWalkStep L r m (offset + 1 + i) ⟨true, s, offset⟩ =
            ⟨true, s, offset⟩ := by simp [targetRecordWalkStep]
        rw [hdone, loopN_unchanged _ _ hf, targetRecordScan.eq_2, ite_eq_right hlast]
        dsimp only
        rw [ite_eq_left hmatch]
        rfl
      · have hnext : targetRecordWalkStep L r m offset ⟨false, s, previous⟩ = ⟨false, nxt,
          offset⟩ := by
          simp only [targetRecordWalkStep, Bool.false_eq_true, false_or, ite_eq_right hlast]
          exact ite_eq_right hmatch
        rw [hnext, targetRecordScan.eq_2, ite_eq_right hlast]
        dsimp only
        rw [ite_eq_right hmatch]
        exact ih nxt (offset + 1) offset

end Sandwich
