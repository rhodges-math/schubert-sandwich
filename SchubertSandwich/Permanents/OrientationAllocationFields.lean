import SchubertSandwich.Permanents.OrientationAllocationWire
import SchubertSandwich.Permanents.OrientationIntervalSize

/-! # Deadline fields of the interval writer

The block capacity and prefix multiplicity readers agree with the finite deadline jobs.
Bounded natural prefixes count the same jobs as finite sums, including blocks of multiplicity zero.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

namespace AllocationWireFields

/-- The local block position determines the same capacity in both descriptions. -/
theorem capacity_readback {V s : ℕ} (fields : AllocationWireFields)
    (hs : fields.segments = s) (site : Fin (V * (2 * s))) :
    fields.capacity site.val = deadlineBlockCapacity V s site := by
  unfold capacity blockWidth
  rw [hs]
  rfl

/-- The last site's reduced multiplicity uses the same finite vertex target. -/
theorem multiplicity_readback {V s : ℕ} (fields : AllocationWireFields)
    (hs : fields.segments = s) (b : Fin V → ℕ)
    (ht : ∀ v, fields.target v.val = b v) (site : Fin (V * (2 * s))) :
    fields.multiplicity site.val = deadlineBlockMultiplicity s (fun _ => 0) b site := by
  unfold multiplicity blockWidth
  rw [hs]
  have htarget := ht (finProdFinEquiv.symm site).1
  change fields.target (site.val / (2 * s)) = b (finProdFinEquiv.symm site).1 at htarget
  rw [htarget, capacity_readback fields hs]
  rfl

private theorem range_prefix_sum {M : ℕ} (weight : ℕ → ℕ) (limit : ℕ) (hlimit : limit ≤ M) :
    (∑ i ∈ Finset.range limit, weight i) =
      ∑ i : Fin M, if i.val < limit then weight i.val else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < limit then weight i else 0) M]
  have hfilter : (Finset.range M).filter (fun i => i < limit) = Finset.range limit := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [← Finset.sum_filter, hfilter]

/-- Every bounded prefix counts the labelled finite jobs with an earlier deadline. -/
theorem prefixOffset_readback {V s : ℕ} (fields : AllocationWireFields)
    (hs : fields.segments = s) (b : Fin V → ℕ)
    (ht : ∀ v, fields.target v.val = b v) (limit : ℕ) (hlimit : limit ≤ V * (2 * s)) :
    fields.prefixOffset limit =
      ∑ site : Fin (V * (2 * s)),
        if site.val < limit then deadlineBlockMultiplicity s (fun _ => 0) b site else 0 := by
  rw [prefixOffset, range_prefix_sum fields.multiplicity limit hlimit]
  apply Finset.sum_congr rfl
  intro site _
  by_cases hlt : site.val < limit
  · rw [ite_eq_left hlt, ite_eq_left hlt, multiplicity_readback fields hs b ht]
  · rw [ite_eq_right hlt, ite_eq_right hlt]

/-- The raw prefix-job total equals the cardinality of the finite labelled deadline jobs. -/
theorem prefixCount_readback {V s : ℕ} (fields : AllocationWireFields)
    (hs : fields.segments = s) (hv : fields.vertices = V) (b : Fin V → ℕ)
    (ht : ∀ v, fields.target v.val = b v) :
    fields.prefixCount = Fintype.card (DeadlineBlockJob s (fun _ => 0) b) := by
  rw [prefixCount, sites, blockWidth, hs, hv,
    prefixOffset_readback fields hs b ht _ (le_refl _)]
  simp only [Fin.is_lt, ite_true, Fintype.card_sigma, Fintype.card_fin]

end AllocationWireFields

end Permanents
