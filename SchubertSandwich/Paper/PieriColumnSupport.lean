import SchubertSandwich.Paper.PieriPermutations

/-! # Disjoint supports of the separated column factors

A positive column factor moves exactly the predecessor, cut and successor positions.
Cuts separated by at least three therefore yield disjoint commuting factors.
-/

namespace Sandwich

open Permanents Schubert.FinPermutation

/-- The support of a positive two-box column factor is precisely its three positions. -/
theorem columnPieriFactor_support_iff {n : ℕ} (cut : Fin (n - 1)) (hcut : 0 < cut.val)
    (row : Fin n) :
    row ∈ (columnPieriFactor cut).support ↔
      row.val + 1 = cut.val ∨ row.val = cut.val ∨ row.val = cut.val + 1 := by
  simp only [Equiv.Perm.mem_support, ne_eq, Fin.ext_iff]
  rw [columnPieriFactor_apply_val cut hcut]
  split_ifs <;> omega

/-- Three positions around separated cuts have no common moved position. -/
theorem columnPieriFactor_disjoint {n : ℕ} (left right : Fin (n - 1))
    (hleft : 0 < left.val) (hright : 0 < right.val) (hsep : left.val + 3 ≤ right.val) :
    Equiv.Perm.Disjoint (columnPieriFactor left) (columnPieriFactor right) := by
  intro row
  by_cases hmove : row ∈ (columnPieriFactor left).support
  · right
    apply Equiv.Perm.notMem_support.mp
    intro hrightMove
    have hl := (columnPieriFactor_support_iff left hleft row).mp hmove
    have hr := (columnPieriFactor_support_iff right hright row).mp hrightMove
    omega
  · left
    exact Equiv.Perm.notMem_support.mp hmove

/-- The factors in the prescribed site-and-tail order have pairwise disjoint supports. -/
theorem pieriColumnFactors_pairwise {m : ℕ} (a : AllocationIntervals m) :
    ((pieriCuts a).map columnPieriFactor).Pairwise Equiv.Perm.Disjoint := by
  rw [pieriCuts, List.map_ofFn, List.pairwise_ofFn]
  intro i j hij
  apply columnPieriFactor_disjoint
    (pieriCut a (finSumFinEquiv.symm i)) (pieriCut a (finSumFinEquiv.symm j))
    (pieriCut_pos a _) (pieriCut_pos a _)
  apply pieriCuts_separated
  simpa only [Equiv.apply_symm_apply] using hij

end Sandwich
