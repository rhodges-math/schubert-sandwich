import SchubertSandwich.Paper.ConditionalTableEntryCode

/-! # Scanning the untagged table-bit description -/

namespace Sandwich

/-- Encoded entries partition the table starting at `start`. The gap chooses the
format and the same advance determines the start of the remaining suffix. -/
def TargetTableEntriesFrom {d : ℕ} (L : ℕ) (m : Fin d → ℕ) :
    ℕ → List TargetAdvanceRecord → Prop
  | start, [] => L < start
  | start, entry :: entries =>
      let gap := targetScoreGap m start
      start ≤ L ∧ entry.isBit = decide (gap < 4 * d) ∧
        TargetTableEntriesFrom L m (start + targetAdvanceLength d L start gap) entries

/-- The construction appends exactly one entry for each start and reaches the end of the table. -/
theorem TargetTableEntriesFrom.map_starts {d L : ℕ} (m : Fin d → ℕ) (hd : 0 < d)
    (entry : ℕ → TargetAdvanceRecord) (fuel start : ℕ) (hfuel : L < start + fuel)
    (hFormat : ∀ s ∈ targetStartsFrom L m fuel start,
      (entry s).isBit = decide (targetScoreGap m s < 4 * d)) :
    TargetTableEntriesFrom L m start ((targetStartsFrom L m fuel start).map entry) := by
  induction fuel generalizing start with
  | zero =>
      simpa only [targetStartsFrom, List.map_nil, TargetTableEntriesFrom, Nat.add_zero] using hfuel
  | succ fuel ih =>
      by_cases past : L < start
      · simpa only [targetStartsFrom, ite_eq_left past, List.map_nil, TargetTableEntriesFrom]
          using past
      · let next := start + targetAdvanceLength d L start (targetScoreGap m start)
        have hstarts : targetStartsFrom L m (fuel + 1) start =
            start :: targetStartsFrom L m fuel next := by
          rw [targetStartsFrom, ite_eq_right past]
        rw [hstarts] at hFormat ⊢
        have step := (targetAdvance_valid (d := d) (L := L) (s := start)
          (g := targetScoreGap m start) hd).1
        have sufficient : L < next + fuel := by dsimp only [next]; omega
        exact ⟨le_of_not_gt past, hFormat start List.mem_cons_self,
          ih next sufficient (fun s hs => hFormat s (List.mem_cons_of_mem _ hs))⟩

/-- Starting at the left of the entry stream, read only the record format determined
by the current gap. Return the start and the entry that represents the specified digit. -/
def scanTargetTableEntries {d : ℕ} (L : ℕ) (m : Fin d → ℕ) (requested : ℕ) :
    ℕ → ℕ → List Bool → Option (ℕ × TargetAdvanceRecord)
  | 0, _, _ => none
  | fuel + 1, start, code =>
      if L < start then none else
        let gap := targetScoreGap m start
        let next := start + targetAdvanceLength d L start gap
        let (entry, tail) := readTargetTableEntry (decide (gap < 4 * d)) code
        if start ≤ requested ∧ requested < next then some (start, entry)
        else scanTargetTableEntries L m requested fuel next tail

end Sandwich
