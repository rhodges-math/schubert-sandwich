import SchubertSandwich.Paper.PieriForwardLastEndpoint
import SchubertSandwich.Paper.PieriForwardLastCovers
import SchubertSandwich.Paper.PieriForwardJobCovers

/-! # Prefixes of the complete Pieri word

The first prefixes are exactly the disjoint job prefixes. After the job phase,
the remaining prefixes are the descending G,B star prefixes with the computed
job endpoint as their initial permutation.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- Prefixes within the job block coincide with the standalone job path. -/
theorem pieriForward_first_vertex {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (k : ℕ) (hk : k ≤ 2 * m) :
    monkPathVertex (pieriInitial a) (pieriForwardEdges a order) k =
      monkPathVertex (pieriInitial a) (pieriJobEdges a order) k := by
  induction k with
  | zero => simp only [monkPathVertex_zero]
  | succ k ih =>
    have hk' : k < 2 * m := by omega
    have hleft := monkPathVertex_succ (pieriInitial a) (pieriForwardEdges a order)
      ⟨k, by omega⟩
    have hright := monkPathVertex_succ (pieriInitial a) (pieriJobEdges a order) ⟨k, hk'⟩
    rw [hleft, hright, ih (by omega)]
    rw [pieriForwardEdges_first a order ⟨k, hk'⟩]

/-- Prefixes after the job block coincide with the standalone descending tail. -/
theorem pieriForward_last_vertex {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (k : ℕ) (hk : k ≤ 2 * (2 * m)) :
    monkPathVertex (pieriInitial a) (pieriForwardEdges a order) (2 * m + k) =
      monkPathVertex (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
        (pieriLastEdges a) k := by
  induction k with
  | zero =>
    simpa only [Nat.add_zero, monkPathVertex_zero] using
      pieriForward_first_vertex a order (2 * m) le_rfl
  | succ k ih =>
    have hk' : k < 2 * (2 * m) := by omega
    have hleft := monkPathVertex_succ (pieriInitial a) (pieriForwardEdges a order)
      ⟨2 * m + k, by omega⟩
    have hright := monkPathVertex_succ
      (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m))
      (pieriLastEdges a) ⟨k, hk'⟩
    rw [show 2 * m + (k + 1) = (2 * m + k) + 1 by omega, hleft, hright,
      ih (by omega)]
    rw [pieriForwardEdges_last a order ⟨k, hk'⟩]

/-- The complete forward word ends at the prescribed relative-cycle target. -/
theorem pieriForward_endpoint {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) :
    monkPathVertex (pieriInitial a) (pieriForwardEdges a order) (3 * (2 * m)) =
      pieriTarget a := by
  have hi : 3 * (2 * m) = 2 * m + 2 * (2 * m) := by omega
  have h := congrArg (fun k : ℕ =>
    monkPathVertex (pieriInitial a) (pieriForwardEdges a order) k) hi
  exact h.trans ((pieriForward_last_vertex a order _ le_rfl).trans
    (pieriLast_endpoint a order))

/-- An allowed job is a Monk step at its selected site in the complete word. -/
theorem pieriForward_job_monkStep {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (i : Fin (2 * m)) (site : Fin m)
    (hallowed : a.allowed (order i) site) :
    MonkStep (pieriCut a (.inl site))
      (monkPathVertex (pieriInitial a) (pieriForwardEdges a order) i.val)
      (pieriForwardEdges a order ⟨i.val, by have := i.isLt; omega⟩) := by
  rw [pieriForward_first_vertex a order _ i.isLt.le,
    pieriForwardEdges_first a order i]
  exact pieriJob_monkStep a order i site hallowed

/-- Each final G,B pair is a column step in the complete forward word. -/
theorem pieriForward_last_columnStep {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (r : Fin (2 * m)) :
    ColumnPieriStep (pieriCut a (.inr r))
      (monkPathVertex (pieriInitial a) (pieriForwardEdges a order) (2 * m + 2 * r.val))
      (monkPathVertex (pieriInitial a) (pieriForwardEdges a order)
        (2 * m + (2 * r.val + 2))) := by
  rw [pieriForward_last_vertex a order _ (by have := r.isLt; omega),
    pieriForward_last_vertex a order _ (by have := r.isLt; omega)]
  exact pieriLast_columnStep a order r

end Sandwich
