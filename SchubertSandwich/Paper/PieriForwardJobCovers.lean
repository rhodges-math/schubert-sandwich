import SchubertSandwich.Paper.PieriForwardJobs
import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsBase

/-! # The first-phase job covers

The two job values differ by two. Their unique intermediate value remains at G,
which lies to the right of both endpoints. Thus every unused job is an upward cover,
independently of the order of the other job swaps.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- Every job swap raises inversion length by one, in every chosen job order. -/
theorem pieriJob_cover {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (i : Fin (2 * m)) :
    UpwardSwap (monkPathVertex (pieriInitial a) (pieriJobEdges a order) i.val)
      (pieriJobEdges a order i) := by
  let V := monkPathVertex (pieriInitial a) (pieriJobEdges a order) i.val
  let job := order i
  have hAeq : V (pieriOpening a job) = pieriInitial a (pieriOpening a job) := by
    simpa [V, job, transpositionEndpoint, pieriJobEdges] using pieriJobPhase_next a order i false
  have hBeq : V (pieriClosing a job) = pieriInitial a (pieriClosing a job) := by
    simpa [V, job, transpositionEndpoint, pieriJobEdges] using pieriJobPhase_next a order i true
  have hGeq : V (pieriIntermediate a job) = pieriInitial a (pieriIntermediate a job) :=
    pieriJobPhase_intermediate a order job i.val i.isLt.le
  have hA := (congrArg Fin.val hAeq).trans (pieriInitial_opening a job)
  have hB := (congrArg Fin.val hBeq).trans (pieriInitial_closing a job)
  have hG := (congrArg Fin.val hGeq).trans (pieriInitial_intermediate a job)
  change UpwardSwap V (pieriOpening a job, pieriClosing a job)
  apply upwardSwap_of_gap_two V _ _ (pieriIntermediate a job) (pieriOpening_lt_closing a job)
  · omega
  · omega
  · exact Or.inr (pieriClosing_lt_intermediate a job job).le

/-- An allowed site makes the current job cover cross that site's prescribed cut. -/
theorem pieriJob_monkStep {m : ℕ} (a : AllocationIntervals m)
    (order : Equiv.Perm (Fin (2 * m))) (i : Fin (2 * m)) (site : Fin m)
    (hallowed : a.allowed (order i) site) :
    MonkStep (pieriCut a (.inl site))
      (monkPathVertex (pieriInitial a) (pieriJobEdges a order) i.val)
      (pieriJobEdges a order i) := by
  have hu := pieriJob_cover a order i
  have hc := (pieriJob_crosses_iff a (order i) site).mpr hallowed
  exact ⟨hu.1, hc.1, hc.2, hu.2⟩

end Sandwich
