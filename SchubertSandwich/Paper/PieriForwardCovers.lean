import SchubertSandwich.Paper.PieriForwardVertices

/-! # Saturation of the complete forward word

Every edge is an upward Bruhat cover: the job block uses its disjoint two-value
gaps, and parity selects the G,H or B,H cover in the final star block.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- Every transposition of the complete forward word raises the permutation length by one. -/
theorem pieriForward_cover {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (i : Fin (3 * (2 * m))) :
    UpwardSwap (monkPathVertex (pieriInitial a) (pieriForwardEdges a order) i.val)
      (pieriForwardEdges a order i) := by
  by_cases hi : i.val < 2 * m
  · let j : Fin (2 * m) := ⟨i.val, hi⟩
    rw [pieriForward_first_vertex a order _ hi.le,
      pieriForwardEdges_first a order j]
    exact pieriJob_cover a order j
  · let j : Fin (2 * (2 * m)) := ⟨i.val - 2 * m, by have := i.isLt; omega⟩
    have hi' : (⟨2 * m + j.val, by have := j.isLt; omega⟩ : Fin (3 * (2 * m))) = i := by
      apply Fin.ext
      dsimp only [j]
      omega
    rw [← hi', pieriForwardEdges_last a order j,
      pieriForward_last_vertex a order _ j.isLt.le]
    let r : Fin (2 * m) := ⟨j.val / 2, by have := j.isLt; omega⟩
    by_cases hj : j.val % 2 = 0
    · have hv : 2 * r.val = j.val := by dsimp only [r]; omega
      simpa only [hv] using pieriLast_even_cover a order r
    · have hv : 2 * r.val + 1 = j.val := by dsimp only [r]; omega
      simpa only [hv] using pieriLast_odd_cover a order r

end Sandwich
