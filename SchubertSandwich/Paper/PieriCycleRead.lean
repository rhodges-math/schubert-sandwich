import SchubertSandwich.Paper.PieriPermutations

/-! # Reading the marked cycle in job order

The three positions of a job occur in the order a,b,g in the relative target cycle.
The list indices identify their successors without changing the position numbering.
-/

namespace Sandwich

open Permanents

/-- The three consecutive entries of a job in the cycle are a,b,g. -/
theorem pieriCycleList_get_job {m : ℕ} (job : Fin (2 * m)) (tag : Fin 3) :
    (pieriCycleList m)[3 * job.val + tag.val + 1]'(by
      rw [pieriCycleList_length]
      have := job.isLt
      have := tag.isLt
      omega) = .inl (job, Equiv.swap (1 : Fin 3) 2 tag) := by
  have hindex : 3 * job.val + tag.val < (2 * m) * 3 := by
    have := job.isLt
    have := tag.isLt
    omega
  change (List.ofFn (pieriCycleTailEvent m))[3 * job.val + tag.val]'(by
    simpa only [List.length_ofFn] using hindex) = _
  rw [List.getElem_ofFn]
  change Sum.inl ((finProdFinEquiv.symm
    (⟨3 * job.val + tag.val, hindex⟩ : Fin ((2 * m) * 3))).1,
      Equiv.swap (1 : Fin 3) 2 (finProdFinEquiv.symm
        (⟨3 * job.val + tag.val, hindex⟩ : Fin ((2 * m) * 3))).2) = _
  apply congrArg Sum.inl
  apply Prod.ext
  · apply Fin.ext
    change (3 * job.val + tag.val) / 3 = job.val
    have := tag.isLt
    omega
  · apply congrArg (Equiv.swap (1 : Fin 3) 2)
    apply Fin.ext
    change (3 * job.val + tag.val) % 3 = tag.val
    have := tag.isLt
    omega

/-- Numbering preserves the job entries in the marked position cycle. -/
theorem pieriPositionCycle_get_job {m : ℕ} (a : AllocationIntervals m)
    (job : Fin (2 * m)) (tag : Fin 3) :
    (pieriPositionCycle a)[3 * job.val + tag.val + 1]'(by
      rw [pieriPositionCycle_length]
      have := job.isLt
      have := tag.isLt
      omega) = pieriNumbering a (.inl (job, Equiv.swap (1 : Fin 3) 2 tag)) := by
  simp only [pieriPositionCycle, List.getElem_map, pieriCycleList_get_job]

/-- The head of the marked position cycle is the final position h. -/
theorem pieriPositionCycle_get_zero {m : ℕ} (a : AllocationIntervals m) :
    (pieriPositionCycle a)[0]'(by rw [pieriPositionCycle_length]; omega) = pieriFinal a := rfl

/-- The relative cycle takes every a position to the corresponding b position. -/
theorem pieriPositionCycle_opening {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    (pieriPositionCycle a).formPerm (pieriOpening a job) = pieriClosing a job := by
  have hstep := List.formPerm_apply_lt_getElem (pieriPositionCycle a)
    (pieriPositionCycle_nodup a) (3 * job.val + 1) (by
      rw [pieriPositionCycle_length]
      have := job.isLt
      omega)
  have hzero := pieriPositionCycle_get_job a job 0
  have hone := pieriPositionCycle_get_job a job 1
  change (pieriPositionCycle a)[3 * job.val + 1]'(by
    rw [pieriPositionCycle_length]; have := job.isLt; omega) = pieriOpening a job at hzero
  change (pieriPositionCycle a)[3 * job.val + 2]'(by
    rw [pieriPositionCycle_length]; have := job.isLt; omega) = pieriClosing a job at hone
  rw [hzero, hone] at hstep
  exact hstep

/-- The relative cycle takes every b position to the corresponding g position. -/
theorem pieriPositionCycle_closing {m : ℕ} (a : AllocationIntervals m) (job : Fin (2 * m)) :
    (pieriPositionCycle a).formPerm (pieriClosing a job) = pieriIntermediate a job := by
  have hstep := List.formPerm_apply_lt_getElem (pieriPositionCycle a)
    (pieriPositionCycle_nodup a) (3 * job.val + 2) (by
      rw [pieriPositionCycle_length]
      have := job.isLt
      omega)
  have hone := pieriPositionCycle_get_job a job 1
  have htwo := pieriPositionCycle_get_job a job 2
  change (pieriPositionCycle a)[3 * job.val + 2]'(by
    rw [pieriPositionCycle_length]; have := job.isLt; omega) = pieriClosing a job at hone
  change (pieriPositionCycle a)[3 * job.val + 3]'(by
    rw [pieriPositionCycle_length]; have := job.isLt; omega) = pieriIntermediate a job at htwo
  rw [hone, htwo] at hstep
  exact hstep

end Sandwich
