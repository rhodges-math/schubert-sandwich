import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsCycles

/-! # Disjoint two-swap factorizations

The two final two-point cycle classes force any first factor to be one of the original
swaps. Cancellation then determines the second factor, so only the two commuting orders remain.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm SchubertIntersections

/-- Disjoint ordered transpositions have only their two commuting ordered factorizations. -/
theorem twoSwap_disjoint_factors {n : ℕ} (e f p q : Fin n × Fin n)
    (he : e.1 < e.2) (hf : f.1 < f.2) (hp : p.1 < p.2) (hq : q.1 < q.2)
    (h11 : e.1 ≠ f.1) (h12 : e.1 ≠ f.2) (h21 : e.2 ≠ f.1) (h22 : e.2 ≠ f.2)
    (hprod : swap p.1 p.2 * swap q.1 q.2 = swap e.1 e.2 * swap f.1 f.2) :
    (p = e ∧ q = f) ∨ (p = f ∧ q = e) := by
  let T := swap e.1 e.2 * swap f.1 f.2
  have hTa : T e.1 = e.2 := by
    simp only [T, Perm.mul_apply, swap_apply_of_ne_of_ne h11 h12, swap_apply_left]
  have hTb : T e.2 = e.1 := by
    simp only [T, Perm.mul_apply, swap_apply_of_ne_of_ne h21 h22, swap_apply_right]
  have hTc : T f.1 = f.2 := by
    simp only [T, Perm.mul_apply, swap_apply_left,
      swap_apply_of_ne_of_ne h12.symm h22.symm]
  have hTd : T f.2 = f.1 := by
    simp only [T, Perm.mul_apply, swap_apply_right,
      swap_apply_of_ne_of_ne h11.symm h21.symm]
  have haway (x : Fin n) (hx1 : x ≠ e.1) (hx2 : x ≠ e.2)
      (hx3 : x ≠ f.1) (hx4 : x ≠ f.2) : T x = x := by
    simp only [T, Perm.mul_apply, swap_apply_of_ne_of_ne hx3 hx4,
      swap_apply_of_ne_of_ne hx1 hx2]
  have hinvolution (x : Fin n) : T (T x) = x := by
    by_cases h1 : x = e.1
    · simp only [h1, hTa, hTb]
    by_cases h2 : x = e.2
    · simp only [h2, hTa, hTb]
    by_cases h3 : x = f.1
    · simp only [h3, hTc, hTd]
    by_cases h4 : x = f.2
    · simp only [h4, hTc, hTd]
    simp only [haway x h1 h2 h3 h4]
  have hne : e ≠ f := fun h => h11 (congrArg Prod.fst h)
  have hcycle := twoSwap_factor_sameCycle e f p q he hf hne hp hq hprod
  have hfirst : p = e ∨ p = f := by
    rcases (sameCycle_involution_iff T hinvolution p.1 p.2).mp hcycle with hfix | hmove
    · exact (hp.ne hfix.symm).elim
    · by_cases h1 : p.1 = e.1
      · left
        apply Prod.ext h1
        rwa [h1, hTa] at hmove
      by_cases h2 : p.1 = e.2
      · have hback : p.2 = e.1 := by rwa [h2, hTb] at hmove
        rw [h2, hback] at hp
        exact ((not_lt_of_gt he) hp).elim
      by_cases h3 : p.1 = f.1
      · right
        apply Prod.ext h3
        rwa [h3, hTc] at hmove
      by_cases h4 : p.1 = f.2
      · have hback : p.2 = f.1 := by rwa [h4, hTd] at hmove
        rw [h4, hback] at hp
        exact ((not_lt_of_gt hf) hp).elim
      have hback : p.2 = p.1 := by
        rwa [haway p.1 h1 h2 h3 h4] at hmove
      exact (hp.ne hback.symm).elim
  have hcomm : swap e.1 e.2 * swap f.1 f.2 = swap f.1 f.2 * swap e.1 e.2 := by
    apply (disjoint_swap_swap ?_).commute.eq
    simp_all [List.nodup_cons, he.ne, hf.ne]
  rcases hfirst with rfl | rfl
  · exact Or.inl ⟨rfl, ordered_swap_injective hq hf (mul_left_cancel hprod)⟩
  · exact Or.inr ⟨rfl, ordered_swap_injective hq he (mul_left_cancel (hprod.trans hcomm))⟩

end Schubert.FinPermutation
