import SchubertSandwich.Paper.ConditionalSequenceCount
import SchubertSandwich.Paper.ConditionalTargetScores
import SchubertSandwich.Paper.ConditionalTargetAdvanceBounds
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Bounds

/-! # Counting starts by dyadic classes of advances -/

namespace Sandwich

private theorem minimumSeparation_le_targetScoreGap {d : ℕ} (hd : 2 ≤ d)
    (m : Fin d → ℕ) (s : ℕ) :
    minimumScoreSeparation hd (fun i => (m i : ℝ)) s ≤ targetScoreGap m s := by
  obtain ⟨j, i, _, _, hne, _, _, hgap, _⟩ := firstTwoTargetScores hd m s
  have h := minimumScoreSeparation_le_pair hd (fun k => (m k : ℝ)) s hne
  have heq (k : Fin d) :
      (targetScore m s k : ℝ) = (m k : ℝ) + ((k.val : ℝ) + 1) * s := by
    simp only [targetScore, targetCoordinateNumber, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
  rw [← heq j, ← heq i] at h
  have hg : (targetScore m s i : ℝ) = (targetScore m s j : ℝ) + targetScoreGap m s := by
    exact_mod_cast hgap
  rw [abs_of_nonpos (by linarith : (targetScore m s j : ℝ) - targetScore m s i ≤ 0)] at h
  linarith

private theorem targetStarts_dyadic_bound {d L : ℕ} (hd : 2 ≤ d) (m : Fin d → ℕ) :
    (targetStarts L m).length ≤ 1 + d.choose 2 * (16 * d + 1) * (1 + Nat.log 2 L) := by
  let starts := (targetStarts L m).toFinset
  have spec := targetStarts_spec (L := L) m (by omega : 0 < d)
  have hcard : starts.card = (targetStarts L m).length :=
    List.toFinset_card_of_nodup spec.2.1
  cases count : starts.card with
  | zero => rw [← hcard, count]; omega
  | succ N =>
    let pos := starts.orderEmbOfFin count
    have hmem (k : Fin (N + 1)) : pos k ∈ targetStarts L m :=
      List.mem_toFinset.mp (starts.orderEmbOfFin_mem count k)
    have hstep (k : Fin N) :
        minimumScoreSeparation hd (fun i => (m i : ℝ)) (pos k.castSucc) / (4 * (d : ℝ)) ≤
          (pos k.succ : ℝ) - pos k.castSucc := by
      have hlt : pos k.castSucc < pos k.succ := pos.strictMono Fin.castSucc_lt_succ
      have hsep := spec.2.2 _ (hmem k.castSucc) _ (hmem k.succ) hlt
      have hL := hsep.trans (spec.1 _ (hmem k.succ)).2
      have hg := minimumSeparation_le_targetScoreGap hd m (pos k.castSucc)
      have ha := targetNonfinalAdvance_ge (by omega : 0 < d) hL hg
      have hsepR :
          (pos k.castSucc : ℝ) + targetAdvanceLength d L (pos k.castSucc)
            (targetScoreGap m (pos k.castSucc)) ≤ pos k.succ := by
        exact_mod_cast hsep
      exact (le_max_right _ _).trans (ha.trans (by linarith))
    rw [← hcard, count]
    exact conditionalSequenceCount hd (fun i => (m i : ℝ)) pos pos.strictMono
      (fun k => spec.1 _ (hmem k)) hstep

/-- The scheduled starts satisfy the polynomial record-count bound by the dyadic advance count. -/
theorem targetNumberOfAdvances_spec : TargetNumberOfAdvances := by
  refine ⟨18, ?_⟩
  intro d L hd hL m
  let c := Nat.clog 2 (L + 2)
  have hlog : 1 + Nat.log 2 L ≤ c := by
    have hp := Nat.pow_log_le_self 2 (by omega : L ≠ 0)
    have h := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
      (show 2 ^ Nat.log 2 L < L + 2 by omega)
    omega
  have hc : 0 < c := by omega
  have hscale : 1 ≤ d ^ 3 * c := by
    exact Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos (by omega)) hc)
  calc
    _ ≤ 1 + d.choose 2 * (16 * d + 1) * (1 + Nat.log 2 L) := targetStarts_dyadic_bound hd m
    _ ≤ 1 + d ^ 2 * (17 * d) * c := Nat.add_le_add_left
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.choose_le_pow d 2) (by omega)) hlog) 1
    _ = 1 + 17 * (d ^ 3 * c) := by ring
    _ ≤ d ^ 3 * c + 17 * (d ^ 3 * c) := Nat.add_le_add_right hscale _
    _ = _ := by ring

end Sandwich
