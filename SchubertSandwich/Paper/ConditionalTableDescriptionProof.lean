import SchubertSandwich.Paper.ConditionalTableDescription
import SchubertSandwich.Paper.ConditionalTableRecordProof
import SchubertSandwich.Paper.ConditionalTableScan
import SchubertSandwich.Paper.TargetPrefix.SlabSelection

/-! # The short list of correct entries for a near-exceptional table -/

namespace Sandwich

open RelativizedClasses Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- A near-exceptional table admits the description formed by appending one verified
entry at each start. Its length is bounded by the general sequence-counting lemma. -/
theorem targetTableDescription_exists
    {Program : Type} {runs : Program → Set ℕ → List Bool → Bool → ℕ → Prop}
    (endpoint : ∀ b : Polynomial ℕ, ∃ p, EndpointReadout b (runs p) tableDigitRequest) :
    ∃ (k count : ℕ), 1 ≤ k ∧ ∃ (program : Program) (power : ℕ),
      ∀ {n ell : ℕ}, 2 ≤ n → 0 < ell →
        let L := 2 ^ ell
        let b := (targetRadixPolynomialNat k).eval n
        let τ := encodedTargetRadius b d[n] L
        ∀ (a : Fin L → Bool) (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v),
          NearPolarExceptional u v w bal τ (targetFromBits b a) →
          ∃ (chart : TargetChart n) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
            (entries : List TargetAdvanceRecord),
            let bins : Fin d[n] → ℕ := fun i => (m i).val
            let starts := targetStarts L bins
            let S := (n + ell) ^ power
            TargetTableEntriesFrom L bins 1 entries ∧ TargetRecordSchedule L bins entries ∧
            (∀ i : Fin entries.length,
              TargetTableRecordReads (runs program) S b (starts.getD i.val 0) u v w chart m a
                (entries.get i)) ∧
            (targetTableDescription (L := L) ![u, v, w] chart m entries).length ≤
              2 * (L.size + 3 * n * Nat.clog 2 (n + 1) + n * (n + 1) + d[n].size + 2 +
                d[n] * targetBinWidth d[n] L) +
              (4 * S + 6) * (count * d[n] ^ 3 * Nat.clog 2 (L + 2)) + 8 := by
  classical
  obtain ⟨k, hk, program, power, record⟩ := targetTableRecord_exists endpoint
  obtain ⟨count, countBound⟩ := targetNumberOfAdvances_spec
  refine ⟨k, count, hk, program, power, ?_⟩
  intro n ell hn hell L b τ a u v w bal near
  have hb : 0 < b := by have := targetRadixPolynomial_spacingBox k n; omega
  have hd : 2 ≤ d[n] := by nlinarith
  have hL : 2 ≤ L := Nat.pow_le_pow_right Nat.zero_lt_two hell
  obtain ⟨chart, x, hx, hdist, η, hη, m, hbinned, hzero⟩ :=
    targetAdmissibleChartWithBins hn hb u v w bal (targetFromBits b a) near
  let bins : Fin d[n] → ℕ := fun i => (m i).val
  let starts := targetStarts L bins
  let S := (n + ell) ^ power
  have chooseEntry (s : ℕ) (present : s ∈ starts) :
      ∃ entry : TargetAdvanceRecord, entry.Fits S ∧
        TargetTableRecordReads (runs program) S b s u v w chart m a entry := by
    obtain ⟨pos, valid⟩ := (targetStarts_spec (L := L) bins (by omega : 0 < d[n])).1 s present
    let index : Fin L := ⟨s - 1, by omega⟩
    have hs : index.val + 1 = s := Nat.sub_add_cancel pos
    simpa only [hs] using record hn hell u v w bal chart a x hx η m hη hdist hbinned hzero index
  let select (s : ℕ) : TargetAdvanceRecord :=
    if present : s ∈ starts then Classical.choose (chooseEntry s present) else .bit false
  have select_spec (s : ℕ) (present : s ∈ starts) := Classical.choose_spec (chooseEntry s present)
  have correct (s : ℕ) (present : s ∈ starts) : (select s).Fits S ∧
      TargetTableRecordReads (runs program) S b s u v w chart m a (select s) := by
    simpa only [select, dite_eq_left present] using select_spec s present
  let entries := starts.map select
  have hlength : entries.length = starts.length := List.length_map _
  have hformat (s : ℕ) (present : s ∈ starts) :
      (select s).isBit = decide (targetScoreGap bins s < 4 * d[n]) := by
    have hs := (correct s present).2
    cases h : select s with
    | bit v =>
      rw [h] at hs
      simp only [TargetTableRecordReads] at hs
      exact (decide_eq_true hs.1).symm
    | endpoint polynomial root =>
      rw [h] at hs
      simp only [TargetTableRecordReads] at hs
      exact (decide_eq_false (not_lt_of_ge hs.1)).symm
  have hpartition : TargetTableEntriesFrom L bins 1 entries :=
    TargetTableEntriesFrom.map_starts bins (by omega) select L 1 (by omega) hformat
  have hentry (entry : TargetAdvanceRecord) (present : entry ∈ entries) : entry.Fits S := by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp present
    exact (correct s hs).1
  have size := targetTableDescription_length hn ![u, v, w] chart m entries hentry
  rw [hlength] at size
  have entryAt (i : Fin entries.length) :
      entries.get i = select (starts.getD i.val 0) ∧ starts.getD i.val 0 ∈ starts := by
    let j : Fin starts.length := i.cast hlength
    have he : entries.get i = select (starts.get j) := by
      simp only [entries, List.get_eq_getElem, List.getElem_map, j, Fin.val_cast]
    have hs : starts.getD i.val 0 = starts.get j := by
      rw [List.getD_eq_getElem _ _ (show i.val < starts.length from j.isLt)]
      exact rfl
    rw [he, hs]
    exact ⟨rfl, List.get_mem starts j⟩
  refine ⟨chart, m, entries, hpartition, ⟨hlength, ?_⟩, ?_, size.trans ?_⟩
  · intro i
    obtain ⟨eq, mem⟩ := entryAt i
    rw [eq]
    exact hformat _ mem
  · intro i
    obtain ⟨eq, mem⟩ := entryAt i
    rw [eq]
    exact (correct _ mem).2
  · exact Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left (4 * S + 6) (countBound hd hL bins)) _) _

end Sandwich
