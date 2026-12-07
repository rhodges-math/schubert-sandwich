import SchubertSandwich.Permanents.OrientationAllocationFields
import SchubertSandwich.Permanents.AllocationJobNumbering

/-! # Reading the deadline of a numbered prefix job

The natural prefix selector is the finite containing-block sum for `finSigmaFinEquiv`.
Consequently it recovers the deadline of every labelled prefix job, including among empty blocks.
-/

noncomputable section

namespace Permanents.AllocationWireFields

open scoped Classical BigOperators

/-- The raw sum selector recovers the finite deadline of a canonical sigma-Fin job. -/
theorem prefixSite_readback {V s : ℕ} (fields : AllocationWireFields)
    (hs : fields.segments = s) (hv : fields.vertices = V) (b : Fin V → ℕ)
    (ht : ∀ v, fields.target v.val = b v)
    (job : DeadlineBlockJob s (fun _ => 0) b) :
    fields.prefixSite (finSigmaFinEquiv job).val = job.1.val := by
  let weight := deadlineBlockMultiplicity s (fun _ => 0) b
  have hsites : fields.sites = V * (2 * s) := by rw [sites, blockWidth, hs, hv]
  unfold prefixSite
  rw [hsites, ← Fin.sum_univ_eq_sum_range
    (fun site => if fields.prefixOffset site ≤ (finSigmaFinEquiv job).val ∧
      (finSigmaFinEquiv job).val < fields.prefixOffset (site + 1) then site else 0)
    (V * (2 * s))]
  calc
    _ = ∑ site : Fin (V * (2 * s)),
        if allocationJobPrefix weight site.val ≤ (finSigmaFinEquiv job).val ∧
          (finSigmaFinEquiv job).val < allocationJobPrefix weight (site.val + 1)
        then site.val else 0 := by
      apply Finset.sum_congr rfl
      intro site _
      rw [prefixOffset_readback fields hs b ht site.val site.isLt.le,
        prefixOffset_readback fields hs b ht (site.val + 1) (Nat.succ_le_of_lt site.isLt)]
      rfl
    _ = job.1.val := by
      have h := finSigmaFinEquiv_block_sum weight (finSigmaFinEquiv job)
      rw [Equiv.symm_apply_apply] at h
      exact h

end Permanents.AllocationWireFields
