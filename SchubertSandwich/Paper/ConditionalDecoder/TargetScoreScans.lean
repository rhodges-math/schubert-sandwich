import SchubertSandwich.Paper.ConditionalTargetScores
import Mathlib.Data.List.MinMax

/-! # Two minimum scans for the pivot and the score gap -/

namespace Sandwich

private def scoreScanKey {d : ℕ} (m : Fin d → ℕ) (s : ℕ) (i : Fin d) : ℕ :=
  d * targetScore m s i + i.val

/-- Scan the labelled scores once for the least key and again for the least larger key. -/
def targetScoreScans {d : ℕ} (m : Fin d → ℕ) (s : ℕ) : ℕ × ℕ :=
  let keys := (List.finRange d).map (scoreScanKey m s)
  let first := keys.min?.getD 0
  let second := (keys.filter fun k => first < k).min?.getD 0
  (first % d, second / d - first / d)

private theorem scoreScanKey_div {d : ℕ} (m : Fin d → ℕ) (s : ℕ) (i : Fin d) :
    scoreScanKey m s i / d = targetScore m s i := by
  rw [scoreScanKey, Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt), Nat.div_eq_of_lt i.isLt, add_zero]

private theorem scoreScanKey_mod {d : ℕ} (m : Fin d → ℕ) (s : ℕ) (i : Fin d) :
    scoreScanKey m s i % d = i.val := by
  rw [scoreScanKey, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt i.isLt]

/-- The two scans select the paper's pivot and exactly its prescribed score gap. -/
theorem targetScoreScans_spec {d : ℕ} (hd : 2 ≤ d) (m : Fin d → ℕ) (s : ℕ) :
    ∃ p ∈ (targetScoreOrder m s).head?,
      (targetScoreScans m s).1 = p.val ∧ (targetScoreScans m s).2 = targetScoreGap m s := by
  obtain ⟨p, q, tail, horder, hpq, hleast, htie, hgap, hnext⟩ := firstTwoTargetScores hd m s
  let key := scoreScanKey m s
  let keys := (List.finRange d).map key
  have hmem (i : Fin d) : key i ∈ keys := List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
  have hKeyLt (i : Fin d) (hi : i ≠ p) : key p < key i := by
    by_cases hEq : targetScore m s i = targetScore m s p
    · have hne : p.val ≠ i.val := fun h => hi (Fin.ext h.symm)
      have hlt : p.val < i.val := lt_of_le_of_ne (htie i hEq) hne
      simpa only [key, scoreScanKey, hEq, Nat.add_lt_add_iff_left] using hlt
    · have hlt := lt_of_le_of_ne (hleast i) (Ne.symm hEq)
      calc
        key p < d * (targetScore m s p + 1) := by
          simp only [key, scoreScanKey, Nat.mul_add, Nat.mul_one, Nat.add_lt_add_iff_left]
          exact p.isLt
        _ ≤ d * targetScore m s i := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hlt)
        _ ≤ key i := Nat.le_add_right _ _
  have hfirst : keys.min? = some (key p) := by
    refine List.min?_eq_some_iff.mpr ⟨hmem _, ?_⟩
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    by_cases hi : i = p
    · simp [hi]
    · exact (hKeyLt i hi).le
  let rest := keys.filter fun k => key p < k
  have hr (i : Fin d) (hi : i ≠ p) : key i ∈ rest :=
    List.mem_filter.mpr ⟨hmem _, decide_eq_true (hKeyLt i hi)⟩
  have hnonempty := List.ne_nil_of_mem (hr q hpq.symm)
  have hsecond := List.min?_eq_some_min hnonempty
  obtain ⟨i, hi, hei⟩ := List.mem_map.mp (List.mem_filter.mp (List.min?_mem hsecond)).1
  have hilt : key p < key i := by
    rw [hei]
    exact of_decide_eq_true (List.mem_filter.mp (List.min?_mem hsecond)).2
  have hi' : i ≠ p := by
    rintro rfl
    exact (lt_irrefl _) hilt
  have hismall : key i ≤ key q := by
    rw [hei]
    exact (List.min?_eq_some_iff.mp hsecond).2 _ (hr q hpq.symm)
  have hiscore : targetScore m s i ≤ targetScore m s q := by
    have hdiv : key i / d ≤ key q / d := Nat.div_le_div_right hismall
    simpa only [key, scoreScanKey_div] using hdiv
  have hscore : targetScore m s i = targetScore m s p + targetScoreGap m s := by
    exact le_antisymm (hiscore.trans_eq hgap) (hnext i hi')
  have hscans : targetScoreScans m s = (key p % d, key i / d - key p / d) := by
    unfold targetScoreScans
    change (keys.min?.getD 0 % d, _ - _) = _
    rw [hfirst]
    change (key p % d, rest.min?.getD 0 / d - key p / d) = _
    rw [hsecond, hei]
    rfl
  refine ⟨p, by simp [horder], ?_, ?_⟩
  · rw [hscans]
    exact scoreScanKey_mod m s p
  · rw [hscans]
    simp only [key, scoreScanKey_div, hscore, Nat.add_sub_cancel_left]

end Sandwich
