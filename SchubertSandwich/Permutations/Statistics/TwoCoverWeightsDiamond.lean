import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsBase

/-! # The second path across a three-position interval

Starting with the middle factorization, comparison of the other two endpoint
values selects the common-left or common-right factorization. Gap-free ascents
verify both alternative steps, including every intervening position.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm

private theorem middle_second_data {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) (h : UpwardSwap (u * swap a b) (b, c)) :
    u a < u c ∧ ∀ j : Fin n, b < j → j < c → ¬(u a < u j ∧ u j < u c) := by
  have hac := lt_trans hab hbc
  have htop : (u * swap a b) b = u a := by simp only [Perm.mul_apply, swap_apply_right]
  have hbottom : (u * swap a b) c = u c := by
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hac.ne.symm hbc.ne.symm]
  constructor
  · have hv := h.value_lt
    change (u * swap a b) b < (u * swap a b) c at hv
    rwa [htop, hbottom] at hv
  · intro j hbj hjc
    have hja : j ≠ a := (ne_of_gt (lt_trans hab hbj))
    have hjb : j ≠ b := hbj.ne.symm
    have hj : (u * swap a b) j = u j := by
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hja hjb]
    have hg := ((upwardSwap_iff_gap (u * swap a b) (b, c)).mp h).2.2 j hbj hjc
    change ¬((u * swap a b) b < (u * swap a b) j ∧
      (u * swap a b) j < (u * swap a b) c) at hg
    rwa [htop, hbottom, hj] at hg

/-- Increasing upper endpoint values select the common-right factorization of the interval. -/
theorem upward_diamond_right {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) (hfirst : UpwardSwap u (a, b))
    (hsecond : UpwardSwap (u * swap a b) (b, c)) (hv : u b < u c) :
    UpwardSwap u (b, c) ∧ UpwardSwap (u * swap b c) (a, c) := by
  have hac := lt_trans hab hbc
  have hva := hfirst.value_lt
  have hgap1 := ((upwardSwap_iff_gap u (a, b)).mp hfirst).2.2
  obtain ⟨_, hgap2⟩ := middle_second_data u a b c hab hbc hsecond
  constructor
  · apply (upwardSwap_iff_gap u (b, c)).mpr
    refine ⟨hbc, hv, ?_⟩
    intro j hbj hjc hbetween
    exact hgap2 j hbj hjc ⟨lt_trans hva hbetween.1, hbetween.2⟩
  · have ha : (u * swap b c) a = u a := by
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hab.ne hac.ne]
    have hb : (u * swap b c) b = u c := by simp only [Perm.mul_apply, swap_apply_left]
    have hc : (u * swap b c) c = u b := by simp only [Perm.mul_apply, swap_apply_right]
    apply (upwardSwap_iff_gap (u * swap b c) (a, c)).mpr
    refine ⟨hac, ?_, ?_⟩
    · change (u * swap b c) a < (u * swap b c) c
      rwa [ha, hc]
    · intro j haj hjc hbetween
      change (u * swap b c) a < (u * swap b c) j ∧
        (u * swap b c) j < (u * swap b c) c at hbetween
      rw [ha, hc] at hbetween
      by_cases hjb : j = b
      · subst j
        rw [hb] at hbetween
        exact (not_lt_of_gt hv) hbetween.2
      · have hj : (u * swap b c) j = u j := by
          simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hjb hjc.ne]
        rw [hj] at hbetween
        rcases lt_or_gt_of_ne hjb with hjb | hbj
        · exact hgap1 j haj hjb hbetween
        · exact hgap2 j hbj hjc ⟨hbetween.1, lt_trans hbetween.2 hv⟩

/-- Decreasing upper endpoint values select the common-left factorization of the interval. -/
theorem upward_diamond_left {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) (hfirst : UpwardSwap u (a, b))
    (hsecond : UpwardSwap (u * swap a b) (b, c)) (hv : u c < u b) :
    UpwardSwap u (a, c) ∧ UpwardSwap (u * swap a c) (a, b) := by
  have hac := lt_trans hab hbc
  have hgap1 := ((upwardSwap_iff_gap u (a, b)).mp hfirst).2.2
  obtain ⟨hva, hgap2⟩ := middle_second_data u a b c hab hbc hsecond
  constructor
  · apply (upwardSwap_iff_gap u (a, c)).mpr
    refine ⟨hac, hva, ?_⟩
    intro j haj hjc hbetween
    by_cases hjb : j = b
    · subst j
      exact (not_lt_of_gt hv) hbetween.2
    · rcases lt_or_gt_of_ne hjb with hjb | hbj
      · exact hgap1 j haj hjb ⟨hbetween.1, lt_trans hbetween.2 hv⟩
      · exact hgap2 j hbj hjc hbetween
  · have ha : (u * swap a c) a = u c := by simp only [Perm.mul_apply, swap_apply_left]
    have hb : (u * swap a c) b = u b := by
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hab.ne.symm hbc.ne]
    apply (upwardSwap_iff_gap (u * swap a c) (a, b)).mpr
    refine ⟨hab, ?_, ?_⟩
    · change (u * swap a c) a < (u * swap a c) b
      rwa [ha, hb]
    · intro j haj hjb hbetween
      have hj : (u * swap a c) j = u j := by
        simp only [Perm.mul_apply,
          swap_apply_of_ne_of_ne haj.ne.symm (ne_of_lt (lt_trans hjb hbc))]
      change (u * swap a c) a < (u * swap a c) j ∧
        (u * swap a c) j < (u * swap a c) b at hbetween
      rw [ha, hb, hj] at hbetween
      exact hgap1 j haj hjb ⟨lt_trans hva hbetween.1, hbetween.2⟩

end Schubert.FinPermutation
