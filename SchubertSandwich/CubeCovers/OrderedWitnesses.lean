import Mathlib.Data.Finset.Sort

/-! # Strictly ordered witnesses for a finite count

A prefix of the increasing enumeration supplies any requested number up to the
cardinality. Conversely, a strictly increasing list uses distinct elements.
-/

namespace CubeCovers

/-- A finite set has at least `k` elements exactly when it contains an increasing
list of length `k`. -/
theorem le_card_iff_exists_ordered_witnesses {Witness : Type*} [LinearOrder Witness]
    (witnessSet : Finset Witness) (k : ℕ) :
    k ≤ witnessSet.card ↔
      ∃ witnesses : List Witness, witnesses.length = k ∧
        witnesses.Pairwise (· < ·) ∧ ∀ w ∈ witnesses, w ∈ witnessSet := by
  constructor
  · intro hbound
    refine ⟨witnessSet.sort.take k, ?_, witnessSet.sortedLT_sort.pairwise.take, ?_⟩
    · rw [List.length_take, Finset.length_sort, Nat.min_eq_left hbound]
    · intro w hw
      exact (witnessSet.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hw)
  · rintro ⟨witnesses, hlength, horder, hmem⟩
    rw [← hlength, ← List.toFinset_card_of_nodup horder.nodup]
    exact Finset.card_mono fun w hw => hmem w (List.mem_toFinset.mp hw)

end CubeCovers
