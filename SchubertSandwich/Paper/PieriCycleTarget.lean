import SchubertSandwich.Paper.PieriCycleRead

/-! # Values at marked positions in the target permutation

Right multiplication by the marked cycle sends a to b, b to g, and g to the next job's a.
The last g returns to h, and h returns to the first a.
-/

namespace Sandwich

open Permanents

/-- The target value at an a position is the old b value. -/
theorem pieriTarget_opening {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    (pieriTarget a (pieriOpening a job)).val = 3 * job.val + 2 := by
  change (pieriInitial a ((pieriPositionCycle a).formPerm (pieriOpening a job))).val = _
  rw [pieriPositionCycle_opening, pieriInitial_closing]

/-- The target value at a b position is the old g value. -/
theorem pieriTarget_closing {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    (pieriTarget a (pieriClosing a job)).val = 3 * job.val + 1 := by
  change (pieriInitial a ((pieriPositionCycle a).formPerm (pieriClosing a job))).val = _
  rw [pieriPositionCycle_closing, pieriInitial_intermediate]

/-- The target value at g is the next marked a value, or the final h value. -/
theorem pieriTarget_intermediate {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    (pieriTarget a (pieriIntermediate a job)).val = 3 * job.val + 3 := by
  have hget := pieriPositionCycle_get_job a job 2
  change (pieriPositionCycle a)[3 * job.val + 3]'(by
    rw [pieriPositionCycle_length]; have := job.isLt; omega) = pieriIntermediate a job at hget
  by_cases hnext : job.val + 1 < 2 * m
  · let next : Fin (2 * m) := ⟨job.val + 1, hnext⟩
    have hnextGet := pieriPositionCycle_get_job a next 0
    have hi : 3 * next.val + 0 + 1 = 3 * job.val + 3 + 1 := by dsimp [next]; omega
    simp only [Fin.val_zero, hi] at hnextGet
    have hstep := List.formPerm_apply_lt_getElem (pieriPositionCycle a)
      (pieriPositionCycle_nodup a) (3 * job.val + 3) (by
        rw [pieriPositionCycle_length]; omega)
    rw [hget, hnextGet] at hstep
    change (pieriInitial a ((pieriPositionCycle a).formPerm (pieriIntermediate a job))).val = _
    rw [hstep]
    change (pieriInitial a (pieriOpening a next)).val = _
    rw [pieriInitial_opening]
    dsimp only [next]
    omega
  · have hlast : job.val + 1 = 2 * m := by have := job.isLt; omega
    have hstep := List.formPerm_apply_getElem (pieriPositionCycle a)
      (pieriPositionCycle_nodup a) (3 * job.val + 3) (by
        rw [pieriPositionCycle_length]; omega)
    have hmod : (3 * job.val + 3 + 1) % (pieriPositionCycle a).length = 0 := by
      rw [pieriPositionCycle_length]
      have heq : 3 * job.val + 3 + 1 = 3 * (2 * m) + 1 := by omega
      rw [heq, Nat.mod_self]
    simp only [hget, hmod, pieriPositionCycle_get_zero] at hstep
    change (pieriInitial a ((pieriPositionCycle a).formPerm (pieriIntermediate a job))).val = _
    rw [hstep, pieriInitial_final]
    omega

/-- The target at h has value zero, including the empty-job construction. -/
theorem pieriTarget_final {m : ℕ} (a : AllocationIntervals m) :
    (pieriTarget a (pieriFinal a)).val = 0 := by
  by_cases hm : m = 0
  · subst m
    have h := (pieriTarget a (pieriFinal a)).isLt
    change _ < 1 at h
    omega
  · have hfirst : 0 < 2 * m := by omega
    let first : Fin (2 * m) := ⟨0, hfirst⟩
    have hget := pieriPositionCycle_get_job a first 0
    have hstep := List.formPerm_apply_lt_getElem (pieriPositionCycle a)
      (pieriPositionCycle_nodup a) 0 (by rw [pieriPositionCycle_length]; omega)
    rw [pieriPositionCycle_get_zero] at hstep
    change (pieriPositionCycle a)[1]'(by rw [pieriPositionCycle_length]; omega) =
      pieriOpening a first at hget
    rw [hget] at hstep
    change (pieriInitial a ((pieriPositionCycle a).formPerm (pieriFinal a))).val = _
    rw [hstep, pieriInitial_opening]
    rfl

end Sandwich
