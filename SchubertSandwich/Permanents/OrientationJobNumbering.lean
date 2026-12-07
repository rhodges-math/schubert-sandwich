import SchubertSandwich.Permanents.OrientationForcedSites

/-! # The ordered edge, prefix and forced job blocks

Edges precede the deadline jobs numbered by `finSigmaFinEquiv`, followed by the capacity-one
singleton jobs. Their total cardinality is twice the number of sites under the target-sum equality.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

private def orientationJobBlocks {V E s : ℕ} (b : Fin V → ℕ) :
    OrientationTwoJob (E := E) s b ≃
      Fin ((E + ∑ site, deadlineBlockMultiplicity s (fun _ => 0) b site) + V * s) :=
  ((((Equiv.refl (Fin E)).sumCongr finSigmaFinEquiv).trans finSumFinEquiv).sumCongr
    (deadlineForcedSiteNumbering V s)).trans finSumFinEquiv

/-- Consecutively number edges, site-ordered prefix jobs and site-ordered forced jobs. -/
def orientationTwoJobNumbering {V E s : ℕ} (hs : 0 < s) (b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) (hbalance : ∑ v, b v = E) :
    OrientationTwoJob (E := E) s b ≃ Fin (2 * (V * (2 * s))) :=
  (orientationJobBlocks b).trans (finCongr (by
    have hc := Fintype.card_congr (orientationJobBlocks (E := E) (s := s) b)
    rw [Fintype.card_fin] at hc
    exact hc.symm.trans (orientationTwo_job_card hs b hb hbalance)))

/-- Original graph edges occupy the first job block. -/
theorem orientationTwoJobNumbering_edge {V E s : ℕ} (hs : 0 < s) (b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) (hbalance : ∑ v, b v = E) (edge : Fin E) :
    (orientationTwoJobNumbering hs b hb hbalance (.inl (.inl edge))).val = edge.val := rfl

/-- A deadline job follows the edges and retains Mathlib's ordered sigma-Fin ordinal. -/
theorem orientationTwoJobNumbering_prefix {V E s : ℕ} (hs : 0 < s) (b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) (hbalance : ∑ v, b v = E)
    (job : DeadlineBlockJob s (fun _ => 0) b) :
    (orientationTwoJobNumbering hs b hb hbalance (.inl (.inr job))).val =
      E + (finSigmaFinEquiv job).val := rfl

/-- Forced singleton jobs follow the edges and all labelled prefix jobs. -/
theorem orientationTwoJobNumbering_forced {V E s : ℕ} (hs : 0 < s) (b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) (hbalance : ∑ v, b v = E)
    (site : {site : Fin (V * (2 * s)) // deadlineBlockCapacity V s site = 1}) :
    (orientationTwoJobNumbering hs b hb hbalance (.inr site)).val =
      E + (∑ site, deadlineBlockMultiplicity s (fun _ => 0) b site) +
        (deadlineForcedSiteNumbering V s site).val := rfl

end Permanents
