import SchubertSandwich.Permanents.OrientationIntervalData

/-! # Regrouping the prefix factors of an oriented graph

Each chosen edge head contributes a prefix ending at its vertex block.
Grouping these factors by vertex indegree and then by deadline gives the
same polynomial as the labelled deadline jobs used in the block count.
-/

noncomputable section

namespace Permanents

open scoped Classical BigOperators

/-- A prefix-eligible job contributes exactly its prefix sum of site variables. -/
theorem allocationPolynomial_prefix {J : Type*} [Fintype J] {K : ℕ}
    (deadline : J → Fin K) :
    allocationPolynomial (fun job (site : Fin K) => site.val ≤ (deadline job).val) =
      ∏ job, allocationPrefix K ((deadline job).val + 1) := by
  unfold allocationPolynomial
  apply Finset.prod_congr rfl
  intro job _
  unfold allocationPrefix
  apply Finset.sum_congr rfl
  intro site _
  by_cases h : site.val ≤ (deadline job).val
  · have hlt : site.val < (deadline job).val + 1 := by omega
    simp only [h, hlt, ite_true]
  · have hlt : ¬site.val < (deadline job).val + 1 := by omega
    simp only [h, hlt, ite_false]

/-- Grouping labelled deadline copies gives one prefix power per site. -/
theorem deadlineBlock_prefix_product {V s : ℕ} (β b : Fin V → ℕ) :
    allocationPolynomial (fun (job : DeadlineBlockJob s β b) (site : Fin (V * (2 * s))) =>
        site.val ≤ job.1.val) =
      ∏ site : Fin (V * (2 * s)),
        allocationPrefix (V * (2 * s)) (site.val + 1) ^ deadlineBlockMultiplicity s β b site := by
  rw [allocationPolynomial_prefix, Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A product over vertex-block endpoints is a product supported on the blocks' final sites. -/
theorem orientationBlockEnd_product {V s : ℕ} (hs : 0 < s) (β : Fin V → ℕ) :
    (∏ v, allocationPrefix (V * (2 * s)) (orientationBlockEnd s v) ^ β v) =
      ∏ site : Fin (V * (2 * s)), allocationPrefix (V * (2 * s)) (site.val + 1) ^
        (if (finProdFinEquiv.symm site).2.val + 1 = 2 * s then
          β (finProdFinEquiv.symm site).1 else 0) := by
  rw [← Equiv.prod_comp (finProdFinEquiv : Fin V × Fin (2 * s) ≃ Fin (V * (2 * s))),
    Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro v _
  let last : Fin (2 * s) := ⟨2 * s - 1, by omega⟩
  rw [Finset.prod_eq_single last]
  · simp only [Equiv.symm_apply_apply]
    rw [ite_eq_left (by dsimp only [last]; omega)]
    congr 2
    change (v.val + 1) * (2 * s) = (2 * s - 1) + (2 * s) * v.val + 1
    rw [Nat.add_mul, one_mul, Nat.mul_comm v.val (2 * s)]
    omega
  · intro position _ hne
    simp only [Equiv.symm_apply_apply]
    have hnot : position.val + 1 ≠ 2 * s := by
      intro heq
      apply hne
      apply Fin.ext
      dsimp only [last]
      omega
    simp only [hnot, ite_false, pow_zero]
  · simp only [Finset.mem_univ, not_true_eq_false, false_implies]

/-- Adding selected edge-head copies to the background copies gives the full deadline count. -/
theorem deadlineBlockMultiplicity_add {V s : ℕ} (β b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) (site : Fin (V * (2 * s))) :
    (if (finProdFinEquiv.symm site).2.val + 1 = 2 * s then
        β (finProdFinEquiv.symm site).1 else 0) +
      deadlineBlockMultiplicity s (fun _ => 0) b site = deadlineBlockMultiplicity s β b site := by
  dsimp only [deadlineBlockMultiplicity]
  split_ifs
  · have := hb (finProdFinEquiv.symm site).1
    omega
  · exact Nat.zero_add _

/-- Prefix powers at the block ends and background prefixes give the labelled deadline jobs. -/
theorem deadlineBlock_polynomial {V s : ℕ} (hs : 0 < s) (β b : Fin V → ℕ)
    (hb : ∀ v, b v ≤ 2) :
    ((∏ v, allocationPrefix (V * (2 * s)) (orientationBlockEnd s v) ^ β v) *
      ∏ job : DeadlineBlockJob s (fun _ => 0) b,
        allocationPrefix (V * (2 * s)) (job.1.val + 1)) =
      allocationPolynomial (fun (job : DeadlineBlockJob s β b) (site : Fin (V * (2 * s))) =>
        site.val ≤ job.1.val) := by
  rw [orientationBlockEnd_product hs, ← allocationPolynomial_prefix, deadlineBlock_prefix_product,
    deadlineBlock_prefix_product, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro site _
  rw [← pow_add, deadlineBlockMultiplicity_add _ b hb]

end Permanents
