import SchubertSandwich.Paper.ConditionalDecoder.TargetAdvice
import Lean

/-! # The schedule lookup needs only one round per advice record -/

namespace Sandwich

/-- Iterate the starting positions and count records until the requested block is reached. -/
def targetRecordScan {d : ℕ} (L : ℕ) (m : Fin d → ℕ) (r : ℕ) :
    ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _, _ => none
  | fuel + 1, s, record => if L < s then none else
      let next := s + targetAdvanceLength d L s (targetScoreGap m s)
      if s ≤ r ∧ r < next then some (s, record)
      else targetRecordScan L m r fuel next (record + 1)

private theorem startRange_succ {d : ℕ} (L : ℕ) (m : Fin d → ℕ) (fuel s : ℕ) :
    Sandwich.targetStartsFrom L m (fuel + 1) s = if L < s then [] else
      s :: Sandwich.targetStartsFrom L m fuel (s + targetAdvanceLength d L s (targetScoreGap
        m s)) := rfl

/-- The scan visits the deterministic starts in their record order. -/
private theorem targetRecordScan_eq {d : ℕ} (L : ℕ) (m : Fin d → ℕ) (r fuel s record : ℕ) :
    targetRecordScan L m r fuel s record =
      ((Sandwich.targetStartsFrom L m fuel s).zipIdx record).find?
        (fun x => x.1 ≤ r ∧ r < x.1 + targetAdvanceLength d L x.1 (targetScoreGap m x.1)) := by
  induction fuel generalizing s record with
  | zero => rfl
  | succ fuel ih =>
    rw [targetRecordScan.eq_2, startRange_succ]
    by_cases hs : L < s
    · simp [hs]
    · simp only [ite_eq_right hs, List.zipIdx_cons, List.find?_cons]
      split
      · rename_i h
        rw [decide_eq_true h]
      · rename_i h
        rw [decide_eq_false h]
        exact ih _ _

/-- The available record count suffices as loop fuel, including scans that find no address. -/
private theorem targetRecordScan_shorten {d : ℕ} (L : ℕ) (m : Fin d → ℕ)
    (r fuel s record : ℕ) :
    targetRecordScan L m r (Sandwich.targetStartsFrom L m fuel s).length s record =
      targetRecordScan L m r fuel s record := by
  induction fuel generalizing s record with
  | zero => rfl
  | succ fuel ih =>
    rw [startRange_succ]
    by_cases hs : L < s
    · simp [hs, targetRecordScan.eq_1, targetRecordScan.eq_2]
    · simp only [ite_eq_right hs, List.length_cons, targetRecordScan.eq_2]
      split
      · rfl
      · exact ih _ _

/-- The bounded record scan returns the containing start and its location in the advice list. -/
theorem targetRecordScan_spec {d L r : ℕ} (m : Fin d → ℕ) (hd : 0 < d)
    (hr₀ : 1 ≤ r) (hr : r ≤ L) (records : List TargetAdvanceRecord)
    (hrecords : TargetRecordSchedule L m records) :
    ∃ s i, targetRecordScan L m r records.length 1 0 = some (s, i) ∧
      (targetStarts L m)[i]? = some s ∧ s ≤ r ∧
      r < s + targetAdvanceLength d L s (targetScoreGap m s) := by
  obtain ⟨s, hs, _⟩ := targetStart_unique m hd hr₀ hr
  let starts := targetStarts L m
  let tests := fun x : ℕ × ℕ => decide (x.1 ≤ r ∧
    r < x.1 + targetAdvanceLength d L x.1 (targetScoreGap m x.1))
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hs.1
  have hsome : ((starts.zipIdx).find? tests).isSome :=
    List.find?_isSome.mpr ⟨(s, i), List.mem_zipIdx_iff_getElem?.mpr hi, decide_eq_true hs.2⟩
  obtain ⟨⟨t, j⟩, ht⟩ := Option.isSome_iff_exists.mp hsome
  have he : targetRecordScan L m r records.length 1 0 = (starts.zipIdx).find? tests := by
    rw [hrecords.1]
    change targetRecordScan L m r (Sandwich.targetStartsFrom L m L 1).length 1 0 = _
    rw [targetRecordScan_shorten, targetRecordScan_eq]
    rfl
  refine ⟨t, j, he.trans ht, ?_, ?_⟩
  · exact List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some ht)
  · have htest : tests (t, j) = true := List.find?_some ht
    exact of_decide_eq_true htest


private theorem startRange_le_mem {d : ℕ} (L : ℕ) (m : Fin d → ℕ) (fuel start t : ℕ)
    (ht : t ∈ Sandwich.targetStartsFrom L m fuel start) : start ≤ t := by
  induction fuel generalizing start with
  | zero => exact (List.not_mem_nil ht).elim
  | succ fuel ih =>
    rw [startRange_succ] at ht
    split at ht
    · exact (List.not_mem_nil ht).elim
    · rcases List.mem_cons.mp ht with rfl | hmem
      · exact le_rfl
      · exact (Nat.le_add_right _ _).trans (ih _ hmem)

private theorem startRange_pairwise {d : ℕ} (L : ℕ) (m : Fin d → ℕ) (hd : 0 < d) (fuel s : ℕ) :
    (Sandwich.targetStartsFrom L m fuel s).Pairwise (· < ·) := by
  induction fuel generalizing s with
  | zero => exact List.Pairwise.nil
  | succ fuel ih =>
    rw [startRange_succ]
    split
    · exact List.Pairwise.nil
    · refine List.pairwise_cons.mpr ⟨?_, ih _⟩
      intro t ht
      have hl := startRange_le_mem L m fuel _ t ht
      have hp := (targetAdvance_valid (L := L) (s := s) (g := targetScoreGap m s) hd).1
      omega

/-- A request before a record's start resolves to a strictly earlier advice entry. -/
theorem targetRecordScan_earlier {d L r s i : ℕ} (m : Fin d → ℕ) (hd : 0 < d)
    (hr₀ : 1 ≤ r) (hrs : r < s) (records : List TargetAdvanceRecord)
    (hrecords : TargetRecordSchedule L m records) (hstart : (targetStarts L m)[i]? = some s) :
    ∃ t j, targetRecordScan L m r records.length 1 0 = some (t, j) ∧ j < i ∧
      (targetStarts L m)[j]? = some t ∧ t ≤ r := by
  have hs := (targetStarts_spec (L := L) m hd).1 s (List.mem_iff_getElem?.mpr ⟨i, hstart⟩)
  obtain ⟨t, j, hscan, hj, ht, _⟩ :=
    targetRecordScan_spec m hd hr₀ (hrs.le.trans hs.2) records hrecords
  refine ⟨t, j, hscan, ?_, hj, ht⟩
  have hp : (targetStarts L m).Pairwise (· < ·) := startRange_pairwise L m hd L 1
  obtain ⟨hjbound, heqj⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hibound, heqi⟩ := List.getElem?_eq_some_iff.mp hstart
  by_contra hn
  rcases lt_or_eq_of_le (Nat.le_of_not_gt hn) with hlt | eq
  · have h := List.pairwise_iff_getElem.mp hp i j hibound hjbound hlt
    rw [heqi, heqj] at h
    omega
  · subst j
    have he : s = t := Option.some.inj (hstart.symm.trans hj)
    omega

end Sandwich
