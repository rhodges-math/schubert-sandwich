import SchubertSandwich.Paper.PieriForwardLastValues
import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsBase

/-! # The prescribed final G,B covers

The G,H value gap is two, with its missing value at the earlier A position.
The following B,H values are consecutive. Both swaps cross every appended cut
and have different left endpoints, so each pair is a two-box column step.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- The G,H swap of each descending pair is an upward cover. -/
theorem pieriLast_even_cover {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (r : Fin (2 * m)) :
    UpwardSwap
      (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
        (pieriLastEdges a) (2 * r.val))
      (pieriLastEdges a ⟨2 * r.val, by have := r.isLt; omega⟩) := by
  let P := monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
  let V := monkPathVertex P (pieriLastEdges a) (2 * r.val)
  have hG : (V (pieriIntermediate a r.rev)).val = 3 * r.rev.val + 1 :=
    pieriLast_even_G a order r
  have hH : (V (pieriFinal a)).val = 3 * (2 * m - r.val) :=
    pieriLast_even_head a order r.val r.isLt.le
  have hA : (V (pieriOpening a r.rev)).val = 3 * r.rev.val + 2 :=
    pieriLast_opening_val a order r.rev (2 * r.val) (by have := r.isLt; omega)
  rw [pieriLastEdges_even]
  change UpwardSwap V (pieriIntermediate a r.rev, pieriFinal a)
  apply upwardSwap_of_gap_two V _ _ (pieriOpening a r.rev) (pieriIntermediate_lt_final a r.rev)
  · have hrev := Fin.val_rev r
    have := r.isLt
    omega
  · omega
  · exact Or.inl (lt_trans (pieriOpening_lt_closing a r.rev)
      (pieriClosing_lt_intermediate a r.rev r.rev)).le

/-- The B,H swap immediately following G,H is an upward cover. -/
theorem pieriLast_odd_cover {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (r : Fin (2 * m)) :
    UpwardSwap
      (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
        (pieriLastEdges a) (2 * r.val + 1))
      (pieriLastEdges a ⟨2 * r.val + 1, by have := r.isLt; omega⟩) := by
  let P := monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
  let V := monkPathVertex P (pieriLastEdges a) (2 * r.val + 1)
  have hB : (V (pieriClosing a r.rev)).val = 3 * r.rev.val := pieriLast_odd_B a order r
  have hH : (V (pieriFinal a)).val = 3 * r.rev.val + 1 := pieriLast_odd_head a order r
  rw [pieriLastEdges_odd]
  change UpwardSwap V (pieriClosing a r.rev, pieriFinal a)
  apply upwardSwap_of_gap_one V _ _ (pieriClosing_lt_final a r.rev)
  omega

/-- The G,H cover crosses any of the appended tail cuts. -/
theorem pieriLast_even_monkStep {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (r cutJob : Fin (2 * m)) :
    MonkStep (pieriCut a (.inr cutJob))
      (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
        (pieriLastEdges a) (2 * r.val))
      (pieriLastEdges a ⟨2 * r.val, by have := r.isLt; omega⟩) := by
  have hu := pieriLast_even_cover a order r
  have hc := pieriLastEdges_cross_tail a ⟨2 * r.val, by have := r.isLt; omega⟩ cutJob
  exact ⟨hu.1, hc.1, hc.2, hu.2⟩

/-- The B,H cover crosses any of the appended tail cuts. -/
theorem pieriLast_odd_monkStep {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (r cutJob : Fin (2 * m)) :
    MonkStep (pieriCut a (.inr cutJob))
      (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
        (pieriLastEdges a) (2 * r.val + 1))
      (pieriLastEdges a ⟨2 * r.val + 1, by have := r.isLt; omega⟩) := by
  have hu := pieriLast_odd_cover a order r
  have hc := pieriLastEdges_cross_tail a ⟨2 * r.val + 1, by have := r.isLt; omega⟩ cutJob
  exact ⟨hu.1, hc.1, hc.2, hu.2⟩

/-- Each prescribed G,B pair is a two-box column step at its appended cut. -/
theorem pieriLast_columnStep {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (r : Fin (2 * m)) :
    ColumnPieriStep (pieriCut a (.inr r))
      (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
        (pieriLastEdges a) (2 * r.val))
      (monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
        (pieriLastEdges a) (2 * r.val + 2)) := by
  let P := monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
  let i : Fin (2 * (2 * m)) := ⟨2 * r.val, by have := r.isLt; omega⟩
  let j : Fin (2 * (2 * m)) := ⟨2 * r.val + 1, by have := r.isLt; omega⟩
  have hfirst := monkPathVertex_succ P (pieriLastEdges a) i
  have hsecond := monkPathVertex_succ P (pieriLastEdges a) j
  refine ⟨pieriLastEdges a i, pieriLastEdges a j,
    pieriLast_even_monkStep a order r r, ?_, ?_, ?_⟩
  · rw [← hfirst]
    exact pieriLast_odd_monkStep a order r r
  · dsimp only [i, j]
    rw [pieriLastEdges_even, pieriLastEdges_odd]
    exact (pieriClosing_lt_intermediate a r.rev r.rev).ne.symm
  · rw [hfirst] at hsecond
    exact hsecond

end Sandwich
