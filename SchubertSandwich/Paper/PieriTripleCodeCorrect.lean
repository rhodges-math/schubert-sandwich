import SchubertSandwich.Paper.PieriTripleCode
import SchubertSandwich.Paper.PieriNaturalColumn
import SchubertSandwich.Paper.PieriNaturalTarget

/-! # The finite permutations written by the Pieri triple code

Correct interval endpoint callbacks identify the natural readers with the
finite initial, column, and target permutations in the external one-based lists.
-/

noncomputable section

namespace Sandwich

open Encodings Permanents

private theorem permutation_read_list {n : ℕ} (p : Equiv.Perm (Fin n)) (read : ℕ → ℕ)
    (hread : ∀ row : Fin n, read row.val = (p row).val) :
    (List.range n).map (fun row => read row + 1) =
      List.ofFn (fun row : Fin n => (p row).val + 1) := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, List.length_ofFn]
  · intro i hi _
    have hin : i < n := by simpa only [List.length_map, List.length_range] using hi
    simpa only [List.getElem_map, List.getElem_range, List.getElem_ofFn] using
      congrArg (fun value => value + 1) (hread ⟨i, hin⟩)

/-- Correct interval readers write precisely the three finite permutations. -/
theorem pieriTripleCode_code {m : ℕ} (a : AllocationIntervals m) (left right : ℕ → ℕ)
    (hleft : ∀ job : Fin (2 * m), left job.val = (a.left job).val)
    (hright : ∀ job : Fin (2 * m), right job.val = (a.right job).val) :
    pieriTripleCode m left right = permutationCode (pieriRank m)
      (List.ofFn fun row : Fin (pieriRank m) => (pieriInitial a row).val + 1)
      (List.ofFn fun row : Fin (pieriRank m) => (pieriColumnPermutation a row).val + 1)
      (List.ofFn fun row : Fin (pieriRank m) => (pieriTarget a row).val + 1) := by
  dsimp only [pieriTripleCode]
  rw [permutation_read_list (pieriInitial a) _
      (pieriNaturalInitial_eq a left right hleft hright),
    permutation_read_list (pieriColumnPermutation a) _
      (pieriNaturalColumn_eq a left right hleft hright),
    permutation_read_list (pieriTarget a) _
      (pieriNaturalTarget_eq a left right hleft hright)]

end Sandwich
