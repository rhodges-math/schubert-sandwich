import SchubertSandwich.Paper.PieriCycleTarget
import SchubertSandwich.SchubertIntersections.TranspositionValues

/-! # The forward Pieri transposition word

The job swaps may be read in any permutation order. They are followed by the
G,H and B,H pairs in descending job order, giving a total of three swaps per job.
-/

noncomputable section

namespace Sandwich

open Permanents

/-- The first phase swaps each job's opening and closing positions in the chosen order. -/
def pieriJobEdges {m : ℕ} (a : AllocationIntervals m) (order : Equiv.Perm (Fin (2 * m)))
    (i : Fin (2 * m)) : Fin (pieriRank m) × Fin (pieriRank m) :=
  (pieriOpening a (order i), pieriClosing a (order i))

/-- Two successive tail swaps belong to one job, with the jobs read in descending order. -/
def pieriLastJob {m : ℕ} (i : Fin (2 * (2 * m))) : Fin (2 * m) :=
  ⟨2 * m - 1 - i.val / 2, by have := i.isLt; omega⟩

/-- An even tail swap exchanges G with H; an odd tail swap exchanges B with H. -/
def pieriLastEdges {m : ℕ} (a : AllocationIntervals m) (i : Fin (2 * (2 * m))) :
    Fin (pieriRank m) × Fin (pieriRank m) :=
  (if i.val % 2 = 0 then pieriIntermediate a (pieriLastJob i)
    else pieriClosing a (pieriLastJob i), pieriFinal a)

/-- The complete word consists of all job swaps and then all descending G,B pairs. -/
def pieriForwardEdges {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (i : Fin (3 * (2 * m))) :
    Fin (pieriRank m) × Fin (pieriRank m) :=
  if h : i.val < 2 * m then pieriJobEdges a order ⟨i.val, h⟩
  else pieriLastEdges a ⟨i.val - 2 * m, by have := i.isLt; omega⟩

/-- The even tail position of pair r belongs to the reversed job r. -/
@[simp] theorem pieriLastJob_even {m : ℕ} (r : Fin (2 * m)) :
    pieriLastJob (⟨2 * r.val, by have := r.isLt; omega⟩ : Fin (2 * (2 * m))) = r.rev := by
  apply Fin.ext
  dsimp only [pieriLastJob]
  simp only [Fin.val_rev]
  omega

/-- The odd tail position belongs to the same reversed job as its preceding even position. -/
@[simp] theorem pieriLastJob_odd {m : ℕ} (r : Fin (2 * m)) :
    pieriLastJob (⟨2 * r.val + 1, by have := r.isLt; omega⟩ : Fin (2 * (2 * m))) = r.rev := by
  apply Fin.ext
  dsimp only [pieriLastJob]
  simp only [Fin.val_rev]
  omega

/-- The first swap of a tail pair is the G,H transposition. -/
@[simp] theorem pieriLastEdges_even {m : ℕ} (a : AllocationIntervals m) (r : Fin (2 * m)) :
    pieriLastEdges a ⟨2 * r.val, by have := r.isLt; omega⟩ =
      (pieriIntermediate a r.rev, pieriFinal a) := by
  simp [pieriLastEdges]

/-- The second swap of a tail pair is the B,H transposition. -/
@[simp] theorem pieriLastEdges_odd {m : ℕ} (a : AllocationIntervals m) (r : Fin (2 * m)) :
    pieriLastEdges a ⟨2 * r.val + 1, by have := r.isLt; omega⟩ =
      (pieriClosing a r.rev, pieriFinal a) := by
  simp [pieriLastEdges, Nat.add_mod]

/-- The first block of the complete word is the ordered job phase. -/
@[simp] theorem pieriForwardEdges_first {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (i : Fin (2 * m)) :
    pieriForwardEdges a order ⟨i.val, by have := i.isLt; omega⟩ = pieriJobEdges a order i := by
  simp [pieriForwardEdges, i.isLt]

/-- The second block of the complete word is the descending tail phase. -/
@[simp] theorem pieriForwardEdges_last {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (i : Fin (2 * (2 * m))) :
    pieriForwardEdges a order ⟨2 * m + i.val, by have := i.isLt; omega⟩ =
      pieriLastEdges a i := by
  have hnot : ¬2 * m + i.val < 2 * m := by omega
  simp [pieriForwardEdges, hnot]

end Sandwich
