import SchubertSandwich.Permanents.NestedBlockCountProduct
import SchubertSandwich.Permanents.BlockEligibleCounts

/-! # Deadline jobs in consecutive capacity blocks

Each vertex has a block of twice the segment count many sites. The first
half has capacity one and the second half capacity two. Only the final
deadline of a block carries the difference between its two vertex labels.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

/-- Capacities one and two on the first and second halves of a vertex block. -/
def deadlineLocalCapacity (s : ℕ) (position : Fin (2 * s)) : ℕ :=
  if position.val < s then 1 else 2

/-- The capacity of a site in the row-major sequence of vertex blocks. -/
def deadlineBlockCapacity (V s : ℕ) (site : Fin (V * (2 * s))) : ℕ :=
  deadlineLocalCapacity s (finProdFinEquiv.symm site).2

/-- The final deadline has multiplicity two plus the vertex excess; other sites match capacity. -/
def deadlineBlockMultiplicity {V : ℕ} (s : ℕ) (β b : Fin V → ℕ)
    (site : Fin (V * (2 * s))) : ℕ :=
  let pair := finProdFinEquiv.symm site
  if pair.2.val + 1 = 2 * s then 2 + β pair.1 - b pair.1
  else deadlineBlockCapacity V s site

/-- Labelled jobs grouped by the site at which their eligibility ends. -/
abbrev DeadlineBlockJob {V : ℕ} (s : ℕ) (β b : Fin V → ℕ) :=
  Σ site : Fin (V * (2 * s)), Fin (deadlineBlockMultiplicity s β b site)

/-- Capacity allocations of all labelled prefix jobs to the consecutive block sites. -/
abbrev deadlineBlockAllocations {V : ℕ} (s : ℕ) (β b : Fin V → ℕ) :=
  CapacityAllocation (fun (job : DeadlineBlockJob s β b) (site : Fin (V * (2 * s))) =>
    site.val ≤ job.1.val) (deadlineBlockCapacity V s)

/-- As integers, deadline multiplicity is capacity plus the excess at the block's last site. -/
theorem deadlineBlockMultiplicity_cast {V s : ℕ} (β b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) (site : Fin (V * (2 * s))) :
    (deadlineBlockMultiplicity s β b site : ℤ) = (deadlineBlockCapacity V s site : ℤ) +
      blockDeadlineExcess (fun v => (β v : ℤ) - b v) (finProdFinEquiv.symm site) := by
  dsimp only [deadlineBlockMultiplicity, blockDeadlineExcess]
  split_ifs with hlast
  · have hcapacity : deadlineBlockCapacity V s site = 2 := by
      unfold deadlineBlockCapacity deadlineLocalCapacity
      rw [ite_eq_right (by omega)]
    rw [hcapacity, Nat.cast_sub (by have := hb (finProdFinEquiv.symm site).1; omega)]
    push_cast
    ring
  · simp only [add_zero]

/-- Summing the last-deadline excesses recovers the sum of vertex excesses. -/
theorem sum_blockDeadlineExcess {V width : ℕ} (hwidth : 0 < width)
    (excess : Fin V → ℤ) :
    (∑ site : Fin (V * width), blockDeadlineExcess excess (finProdFinEquiv.symm site)) =
      ∑ v, excess v := by
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin V × Fin width ≃ Fin (V * width)),
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro v _
  let last : Fin width := ⟨width - 1, by omega⟩
  rw [Finset.sum_eq_single last]
  · simp only [Equiv.symm_apply_apply, blockDeadlineExcess]
    rw [ite_eq_left (by dsimp only [last]; omega)]
  · intro position _ hne
    simp only [Equiv.symm_apply_apply, blockDeadlineExcess]
    apply ite_eq_right
    intro heq
    apply hne
    apply Fin.ext
    dsimp only [last]
    omega
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

/-- Balanced vertex labels make the job count equal the total site capacity. -/
theorem deadlineBlock_capacity_sum {V s : ℕ} (hs : 0 < s) (β b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) (hbalance : ∑ v, β v = ∑ v, b v) :
    (∑ site, deadlineBlockCapacity V s site) = Fintype.card (DeadlineBlockJob s β b) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  apply Int.ofNat_inj.mp
  push_cast
  simp_rw [deadlineBlockMultiplicity_cast β b hb]
  rw [Finset.sum_add_distrib, sum_blockDeadlineExcess (by omega), Finset.sum_sub_distrib]
  have he : (∑ v, (β v : ℤ)) = ∑ v, (b v : ℤ) := by exact_mod_cast hbalance
  rw [he, sub_self, add_zero]

/-- The eligible count of labelled deadline jobs is the suffix sum of their multiplicities. -/
theorem deadlineBlock_eligible_count {V s : ℕ} (β b : Fin V → ℕ)
    (site : Fin (V * (2 * s))) :
    (Finset.univ.filter (fun job : DeadlineBlockJob s β b => site.val ≤ job.1.val)).card =
      ∑ later, if site ≤ later then deadlineBlockMultiplicity s β b later else 0 := by
  rw [Finset.card_filter, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro later _
  by_cases hle : site ≤ later
  · have hle' : site.val ≤ later.val := hle
    simp only [hle, hle', ite_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
  · have hle' : ¬site.val ≤ later.val := hle
    simp only [hle, hle', ite_false, Finset.sum_const_zero]

private theorem eligibleCount_toNat {K : ℕ} (ending capacity : Fin K → ℕ) (site : Fin K) :
    (eligibleCount (fun i => (ending i : ℤ)) (fun i => (capacity i : ℤ)) site).toNat =
      (∑ later, if site ≤ later then ending later else 0) -
        ∑ later, if site < later then capacity later else 0 := by
  have he : (∑ later, if site ≤ later then (ending later : ℤ) else 0) =
      ((∑ later, if site ≤ later then ending later else 0 : ℕ) : ℤ) := by
    push_cast
    rfl
  have hc : (∑ later, if site < later then (capacity later : ℤ) else 0) =
      ((∑ later, if site < later then capacity later else 0 : ℕ) : ℤ) := by
    push_cast
    rfl
  unfold eligibleCount
  rw [he, hc]
  omega

/-- The exact allocation count is the product of the block suffix-excess binomials. -/
theorem deadlineBlock_count_product {V s : ℕ} (hs : 0 < s) (β b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) (hbalance : ∑ v, β v = ∑ v, b v) :
    Nat.card (deadlineBlockAllocations s β b) =
      ∏ v : Fin V, ∏ position : Fin (2 * s),
        (((deadlineLocalCapacity s position : ℤ) +
          ∑ later : Fin V, if v ≤ later then (β later : ℤ) - b later else 0).toNat).choose
            (deadlineLocalCapacity s position) := by
  rw [capacityAllocation_count_product (fun job : DeadlineBlockJob s β b => job.1.val)
    (deadlineBlockCapacity V s) (deadlineBlock_capacity_sum hs β b hb hbalance)]
  simp_rw [deadlineBlock_eligible_count β b]
  simp_rw [← eligibleCount_toNat]
  have hm : (fun site => (deadlineBlockMultiplicity s β b site : ℤ)) =
      fun site => (deadlineBlockCapacity V s site : ℤ) +
        blockDeadlineExcess (fun v => (β v : ℤ) - b v) (finProdFinEquiv.symm site) :=
    funext (deadlineBlockMultiplicity_cast β b hb)
  rw [hm, ← Equiv.prod_comp
    (finProdFinEquiv : Fin V × Fin (2 * s) ≃ Fin (V * (2 * s))), Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro v _
  apply Finset.prod_congr rfl
  intro position _
  rw [eligibleCount_block (by omega)]
  simp only [deadlineBlockCapacity, Equiv.symm_apply_apply]

end Permanents
