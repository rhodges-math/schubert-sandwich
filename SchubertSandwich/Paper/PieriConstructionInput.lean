import SchubertSandwich.Paper.PieriForwardLength
import SchubertSandwich.Paper.PieriInput

/-! # The constructed triple satisfies the single-cycle Pieri restriction -/

noncomputable section

namespace Sandwich

open Permanents Schubert.FinPermutation
open scoped Classical

private def pieriStart {m : ℕ} (a : AllocationIntervals m) (i : Fin (m + 2 * m)) :
    Fin (pieriRank m - 2) :=
  let cut := pieriCut a (finSumFinEquiv.symm i)
  ⟨cut.val - 1, by
    have hp := pieriCut_pos a (finSumFinEquiv.symm i)
    have hl := cut.isLt
    dsimp only [cut] at hl
    omega⟩

private theorem pieriStart_factor {m : ℕ} (a : AllocationIntervals m) (i : Fin (m + 2 * m)) :
    pieriPairFactor (pieriStart a i) = columnPieriFactor (pieriCut a (finSumFinEquiv.symm i)) := by
  unfold pieriPairFactor pieriStart
  congr 1
  apply Fin.ext
  exact Nat.sub_add_cancel (pieriCut_pos a (finSumFinEquiv.symm i))

/-- The site and tail factors are increasing adjacent pairs in disjoint blocks. -/
theorem pieriConstruction_separated {m : ℕ} (a : AllocationIntervals m) :
    IsSeparatedPieriProduct (pieriColumnPermutation a) := by
  refine ⟨List.ofFn (pieriStart a), ?_, ?_⟩
  · apply List.pairwise_ofFn.mpr
    intro i j hij
    left
    have hsep := pieriCuts_separated a (finSumFinEquiv.symm i) (finSumFinEquiv.symm j)
      (by simpa only [Equiv.apply_symm_apply] using hij)
    change (pieriCut a (finSumFinEquiv.symm i)).val - 1 + 3 ≤
      (pieriCut a (finSumFinEquiv.symm j)).val - 1
    have hp := pieriCut_pos a (finSumFinEquiv.symm i)
    omega
  · simp only [pieriColumnPermutation, pieriCuts, List.map_ofFn, Function.comp_def,
      pieriStart_factor]

/-- A positive site count gives the prescribed single cycle and its length. -/
theorem pieriConstruction_singleCycle {m : ℕ} (a : AllocationIntervals m) (hm : 0 < m) :
    IsSingleCyclePieri (pieriInitial a) (pieriColumnPermutation a) (pieriTarget a) := by
  refine ⟨pieriConstruction_separated a, pieriRelative_isCycle a hm, ?_⟩
  rw [pieriTarget_support_card a hm, pieriTarget_length a]
  omega

end Sandwich
