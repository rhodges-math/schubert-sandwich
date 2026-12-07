import SchubertSandwich.Paper.PieriForwardCovers

/-! # Length and relative support of the Pieri endpoints

The saturated forward path proves the required inversion-length difference.
The explicitly prescribed relative cycle contains every job mark and the head,
so its support has one more position than the number of covers.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- Every forward prefix has one inversion more for each completed cover. -/
theorem pieriForward_length_vertex {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (k : ℕ) (hk : k ≤ 3 * (2 * m)) :
    length (monkPathVertex (pieriInitial a) (pieriForwardEdges a order) k) =
      length (pieriInitial a) + k := by
  induction k with
  | zero => simp only [monkPathVertex_zero, Nat.add_zero]
  | succ k ih =>
    have hk' : k < 3 * (2 * m) := by omega
    have h := pieriForward_cover a order ⟨k, hk'⟩
    rw [monkPathVertex_succ _ _ ⟨k, hk'⟩, h.2, ih (by omega), Nat.add_assoc]

/-- The prescribed target is exactly 3d inversion steps above its initial permutation. -/
theorem pieriTarget_length {m : ℕ} (a : AllocationIntervals m) :
    length (pieriTarget a) = length (pieriInitial a) + 3 * (2 * m) := by
  have h := pieriForward_length_vertex a 1 (3 * (2 * m)) le_rfl
  rwa [pieriForward_endpoint] at h

/-- At positive site count the relative target cycle moves all 3d+1 marked positions. -/
theorem pieriTarget_support_card {m : ℕ} (a : AllocationIntervals m) (hm : 0 < m) :
    (((pieriInitial a)⁻¹ * pieriTarget a).support).card = 3 * (2 * m) + 1 := by
  rw [pieriInitial_inv_target, List.support_formPerm_of_nodup _ (pieriPositionCycle_nodup a)]
  · rw [List.card_toFinset, List.dedup_eq_self.mpr (pieriPositionCycle_nodup a)]
    exact pieriPositionCycle_length a
  · intro x heq
    have hlen := congrArg List.length heq
    rw [pieriPositionCycle_length] at hlen
    simp only [List.length_singleton] at hlen
    omega

end Sandwich
