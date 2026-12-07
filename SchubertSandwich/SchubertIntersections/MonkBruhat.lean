import SchubertSandwich.FlagVarieties.TypeA.Permutations.MonkCovers
import SchubertSandwich.FlagVarieties.TypeA.Permutations.BruhatGraded

/-! # Value orientation of crossing covers

Swapping decreasing entries at increasing positions decreases every southwest rank.
Monotonicity of inversion length therefore forces a Monk step to swap increasing values.
-/

namespace SchubertIntersections

open Schubert Schubert.FinPermutation

/-- Swapping weakly decreasing entries at increasing positions weakly decreases Bruhat order. -/
theorem monkSwap_bruhatLE_of_descent {n : ℕ} (x : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) (hvalues : x q ≤ x p) : x * Equiv.swap p q ≤ᴮ x := by
  intro a b
  by_cases hqa : q ≤ a
  · have hpa : p ≤ a := hpq.le.trans hqa
    have hprefix (i : Fin n) : Equiv.swap p q i ≤ a ↔ i ≤ a := by
      by_cases hip : i = p
      · subst i
        simp only [Equiv.swap_apply_left, hqa, hpa]
      · by_cases hiq : i = q
        · subst i
          simp only [Equiv.swap_apply_right, hqa, hpa]
        · simp only [Equiv.swap_apply_of_ne_of_ne hip hiq]
    apply le_of_eq
    unfold bruhatRank
    apply Finset.card_bij (fun i _ => Equiv.swap p q i)
    · intro i hi
      obtain ⟨_, hi, hv⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hprefix i).mpr hi, hv⟩
    · intro i _ j _ heq
      exact (Equiv.swap p q).injective heq
    · intro i hi
      obtain ⟨_, hi, hv⟩ := Finset.mem_filter.mp hi
      refine ⟨Equiv.swap p q i, ?_, Equiv.swap_apply_self p q i⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hprefix i).mpr hi, ?_⟩
      simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_self] using hv
  · unfold bruhatRank
    apply Finset.card_le_card
    intro i hi
    obtain ⟨_, hi, hv⟩ := Finset.mem_filter.mp hi
    have hiq : i ≠ q := by intro heq; subst i; exact hqa hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, ?_⟩
    by_cases hip : i = p
    · subst i
      have hvq : b ≤ x q := by simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_left] using hv
      exact hvq.trans hvalues
    · simpa only [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hip hiq] using hv

/-- A length-increasing Monk step necessarily swaps values in increasing order. -/
theorem _root_.Schubert.FinPermutation.MonkStep.values_lt
    {n : ℕ} {cut : Fin (n - 1)} {x : Equiv.Perm (Fin n)}
    {edge : Fin n × Fin n} (h : MonkStep cut x edge) : x edge.1 < x edge.2 := by
  by_contra hnot
  have hle := length_le_of_strongBruhatLE
    (monkSwap_bruhatLE_of_descent x edge.1 edge.2 h.1 (le_of_not_gt hnot))
  have hlength := h.2.2.2
  omega

end SchubertIntersections
