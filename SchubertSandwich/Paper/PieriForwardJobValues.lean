import SchubertSandwich.Paper.PieriForwardJobs

/-! # The numerical values after all job swaps

The A and B values have exchanged places, whereas G and the final H retain
their initial values. These formulas hold for every order of the first phase.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections

/-- After all job swaps the A position carries value 3i+2. -/
theorem pieriJobs_opening_val {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (job : Fin (2 * m)) :
    (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
      (pieriOpening a job)).val = 3 * job.val + 2 :=
  (congrArg Fin.val (pieriJobPhase_opening a order job)).trans (pieriInitial_closing a job)

/-- After all job swaps the B position carries value 3i. -/
theorem pieriJobs_closing_val {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (job : Fin (2 * m)) :
    (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
      (pieriClosing a job)).val = 3 * job.val :=
  (congrArg Fin.val (pieriJobPhase_closing a order job)).trans (pieriInitial_opening a job)

/-- After all job swaps the G position still carries value 3i+1. -/
theorem pieriJobs_intermediate_val {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (job : Fin (2 * m)) :
    (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
      (pieriIntermediate a job)).val = 3 * job.val + 1 :=
  (congrArg Fin.val (pieriJobPhase_intermediate a order job _ le_rfl)).trans
    (pieriInitial_intermediate a job)

/-- After all job swaps the final H position still carries value 3d. -/
theorem pieriJobs_final_val {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) :
    (monkPathVertex (pieriInitial a) (pieriJobEdges a order) (2 * m)
      (pieriFinal a)).val = 3 * (2 * m) :=
  (congrArg Fin.val (pieriJobPhase_other a order (.inl 0) _ le_rfl)).trans
    (pieriInitial_final a)

end Sandwich
