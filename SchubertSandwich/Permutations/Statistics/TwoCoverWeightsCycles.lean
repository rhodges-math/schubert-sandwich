import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsBase
import SchubertSandwich.Permutations.Statistics.TranspositionCyclesPaths
import Mathlib.Tactic.FinCases

/-! # Cycle constraints on two-transposition factorizations

Two distinct sorted transpositions reduce the identity's cycle count by two.
Consequently every alternate factor has both endpoints in a final orbit. This
follows from the minimal-cycle theorem.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm SchubertIntersections

/-- A second distinct ordered edge joins two different cycles of the first swap. -/
theorem not_sameCycle_swap_of_ordered {n : ℕ} (e f : Fin n × Fin n)
    (he : e.1 < e.2) (hf : f.1 < f.2) (hne : e ≠ f) :
    ¬ SameCycle (swap e.1 e.2) f.1 f.2 := by
  intro hcycle
  rcases (sameCycle_involution_iff (swap e.1 e.2)
    (swap_apply_self e.1 e.2) f.1 f.2).mp hcycle with hfix | hmove
  · exact hf.ne hfix.symm
  · by_cases h1 : f.1 = e.1
    · have h2 : f.2 = e.2 := by simpa only [h1, swap_apply_left] using hmove
      exact hne (Prod.ext h1.symm h2.symm)
    · by_cases h2 : f.1 = e.2
      · have h3 : f.2 = e.1 := by simpa only [h2, swap_apply_right] using hmove
        rw [h2, h3] at hf
        exact (not_lt_of_gt he) hf
      · have hfix : f.2 = f.1 := by
          simpa only [swap_apply_of_ne_of_ne h1 h2] using hmove
        exact hf.ne hfix.symm

/-- A product of two distinct ordered transpositions has the minimal possible cycle count. -/
theorem twoSwap_cycleCount {n : ℕ} (e f : Fin n × Fin n)
    (he : e.1 < e.2) (hf : f.1 < f.2) (hne : e ≠ f) :
    permutationCycleCount (swap e.1 e.2 * swap f.1 f.2) = n - 2 := by
  have hfirst : ¬ SameCycle (1 : Perm (Fin n)) e.1 e.2 :=
    fun h => he.ne (sameCycle_one.mp h)
  have hc1 := cycleCount_swap_join (1 : Perm (Fin n)) e.1 e.2 hfirst
  simp only [one_mul, permutationCycleCount_one, Nat.card_fin] at hc1
  have hc2 := cycleCount_swap_join (swap e.1 e.2) f.1 f.2
    (not_sameCycle_swap_of_ordered e f he hf hne)
  omega

/-- Each edge of an alternate two-swap factorization lies in a final cycle class. -/
theorem twoSwap_factor_sameCycle {n : ℕ} (e f a b : Fin n × Fin n)
    (he : e.1 < e.2) (hf : f.1 < f.2) (hne : e ≠ f)
    (ha : a.1 < a.2) (hb : b.1 < b.2)
    (hprod : swap a.1 a.2 * swap b.1 b.2 = swap e.1 e.2 * swap f.1 f.2) :
    SameCycle (swap e.1 e.2 * swap f.1 f.2) a.1 a.2 := by
  let edges : Fin 2 → Fin n × Fin n := fun i => if i = 0 then a else b
  have hproduct : transpositionProduct edges = swap a.1 a.2 * swap b.1 b.2 := by
    simp [transpositionProduct, edges, List.ofFn_succ]
  have hdistinct (i : Fin 2) : (edges i).1 ≠ (edges i).2 := by
    fin_cases i
    · exact ha.ne
    · exact hb.ne
  have hn : 2 ≤ n := by
    have h := ha
    change a.1.val < a.2.val at h
    have := a.2.isLt
    omega
  have hcount : permutationCycleCount (transpositionProduct edges) = n - 2 := by
    rw [hproduct, hprod]
    exact twoSwap_cycleCount e f he hf hne
  simpa only [hproduct, hprod, edges, ite_true] using
    sameCycle_of_minimal_cycleCount edges hdistinct hn hcount 0

end Schubert.FinPermutation
