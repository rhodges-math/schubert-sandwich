import SchubertSandwich.Permanents.OrientationJobNumbering
import SchubertSandwich.Permanents.OrientationPrefixRead

/-! # Endpoint readback for every ordered allocation job

The edge, deadline and singleton blocks use the same consecutive numbering as the interval
writer. Both inclusive endpoint readers therefore recover each finite job's half-open interval.
-/

noncomputable section

namespace Permanents.AllocationWireFields

open scoped Classical BigOperators

/-- The two endpoint readers recover the interval of every canonically numbered graph job. -/
theorem jobEndpoints_readback {V E s : ℕ} (hs : 0 < s)
    (fields : AllocationWireFields) (hsegments : fields.segments = s)
    (hv : fields.vertices = V) (he : fields.edges = E)
    (endpoints : Fin E → Fin V × Fin V) (b : Fin V → ℕ)
    (hfirst : ∀ edge, fields.first edge.val = (endpoints edge).1.val)
    (hlast : ∀ edge, fields.last edge.val = (endpoints edge).2.val)
    (ht : ∀ vertex, fields.target vertex.val = b vertex)
    (hb : ∀ vertex, b vertex ≤ 2) (hbalance : ∑ vertex, b vertex = E)
    (job : OrientationTwoJob (E := E) s b) :
    (fields.jobLeft (orientationTwoJobNumbering hs b hb hbalance job).val,
      fields.jobRight (orientationTwoJobNumbering hs b hb hbalance job).val) =
      (orientationTwoLeft s endpoints job, orientationTwoRight s endpoints job - 1) := by
  have hcount : fields.prefixCount =
      ∑ site, deadlineBlockMultiplicity s (fun _ => 0) b site := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using
      fields.prefixCount_readback hsegments hv b ht
  rcases job with (edge | job) | site
  · rw [orientationTwoJobNumbering_edge]
    unfold jobLeft jobRight
    dsimp only
    rw [he, ite_eq_left edge.isLt]
    simp only [hfirst, hlast, blockWidth, hsegments, orientationTwoLeft,
      orientationTwoRight, orientationIntervalLeft, orientationIntervalRight, Sum.elim_inl,
      orientationBlockEnd, ite_eq_left edge.isLt]
  · rw [orientationTwoJobNumbering_prefix]
    have hp := (finSigmaFinEquiv job).isLt
    unfold jobLeft jobRight
    dsimp only
    rw [he, hcount, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left,
      fields.prefixSite_readback hsegments hv b ht job]
    simp only [orientationTwoLeft, orientationTwoRight, orientationIntervalLeft,
      orientationIntervalRight, Sum.elim_inl, Sum.elim_inr, Nat.add_sub_cancel]
    rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · rw [orientationTwoJobNumbering_forced]
    unfold jobLeft jobRight
    dsimp only
    rw [he, hcount, ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
      fields.forcedSite_readback hs hsegments site]
    simp only [orientationTwoLeft, orientationTwoRight, Sum.elim_inr, Nat.add_sub_cancel]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end Permanents.AllocationWireFields
