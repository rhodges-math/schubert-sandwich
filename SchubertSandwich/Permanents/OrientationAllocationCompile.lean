import SchubertSandwich.Permanents.OrientationJobRead
import SchubertSandwich.Permanents.OrientationAllocationIntervals

/-! # Correctness of the graph-to-interval endpoint compiler

Consecutive edge, prefix and forced-job labels identify both endpoint arrays with one finite
capacity-two interval problem. Its allocation count has the original graph's orientation residue.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

/-- The endpoint arrays compile the graph to the displayed interval problem and count residue. -/
theorem orientationAllocation_compile {V E s : ℕ} (hs : 0 < s)
    (fields : AllocationWireFields) (hsegments : fields.segments = s)
    (hv : fields.vertices = V) (he : fields.edges = E)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ)
    (hfirst : ∀ edge, fields.first edge.val = (endpoints edge).1.val)
    (hlast : ∀ edge, fields.last edge.val = (endpoints edge).2.val)
    (ht : ∀ vertex, fields.target vertex.val = b vertex)
    (L : ℕ) (hcross : ∀ edge, (endpoints edge).1.val < L ∧ L ≤ (endpoints edge).2.val)
    (hb : ∀ vertex, b vertex ≤ 2)
    (hdegree : ∀ vertex, orientationDegree endpoints vertex - b vertex ≤ 2)
    (hbalance : ∑ vertex, b vertex = E)
    (heven : Even (∑ vertex : Fin V, if vertex.val < L then b vertex else 0)) :
    let horder : ∀ edge, (endpoints edge).1 < (endpoints edge).2 := fun edge => by
      change (endpoints edge).1.val < (endpoints edge).2.val
      exact lt_of_lt_of_le (hcross edge).1 (hcross edge).2
    let numbering := orientationTwoJobNumbering hs b hb hbalance
    let a := orientationAllocationIntervals hs endpoints b horder numbering
    (∀ job, (fields.jobLeft job.val, fields.jobRight job.val) =
      ((a.left job).val, (a.right job).val)) ∧
      Nat.ModEq (2 ^ s) a.count (orientationCount endpoints b) := by
  dsimp only
  constructor
  · intro job
    change (fields.jobLeft job.val, fields.jobRight job.val) =
      (orientationTwoLeft s endpoints ((orientationTwoJobNumbering hs b hb hbalance).symm job),
        orientationTwoRight s endpoints
          ((orientationTwoJobNumbering hs b hb hbalance).symm job) - 1)
    have h := fields.jobEndpoints_readback hs hsegments hv he endpoints b hfirst hlast ht
      hb hbalance ((orientationTwoJobNumbering hs b hb hbalance).symm job)
    simpa only [Equiv.apply_symm_apply] using h
  · exact orientationAllocationIntervals_congr hs L endpoints b hcross hb hdegree hbalance heven _

end Permanents
