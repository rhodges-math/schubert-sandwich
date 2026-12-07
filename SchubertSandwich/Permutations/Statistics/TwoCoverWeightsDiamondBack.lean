import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsDiamond

/-! # Thinness for the three-position diamond

A common-left or common-right increasing path forces the middle path to be increasing.
The endpoint value order makes these two alternatives mutually exclusive, giving the
complete rank-two label classification in one cyclic orientation.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm

private theorem left_second_data {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) (h : UpwardSwap (u * swap a c) (a, b)) :
    u c < u b ∧ ∀ j : Fin n, a < j → j < b → ¬(u c < u j ∧ u j < u b) := by
  have ha : (u * swap a c) a = u c := by simp only [Perm.mul_apply, swap_apply_left]
  have hb : (u * swap a c) b = u b := by
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hab.ne.symm hbc.ne]
  constructor
  · have hv := h.value_lt
    change (u * swap a c) a < (u * swap a c) b at hv
    rwa [ha, hb] at hv
  · intro j haj hjb
    have hj : (u * swap a c) j = u j := by
      simp only [Perm.mul_apply,
        swap_apply_of_ne_of_ne haj.ne.symm (lt_trans hjb hbc).ne]
    have hg := ((upwardSwap_iff_gap (u * swap a c) (a, b)).mp h).2.2 j haj hjb
    change ¬((u * swap a c) a < (u * swap a c) j ∧
      (u * swap a c) j < (u * swap a c) b) at hg
    rwa [ha, hb, hj] at hg

private theorem right_second_data {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) (h : UpwardSwap (u * swap b c) (a, c)) :
    u a < u b ∧ ∀ j : Fin n, a < j → j < c → j ≠ b → ¬(u a < u j ∧ u j < u b) := by
  have ha : (u * swap b c) a = u a := by
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hab.ne (lt_trans hab hbc).ne]
  have hc : (u * swap b c) c = u b := by simp only [Perm.mul_apply, swap_apply_right]
  constructor
  · have hv := h.value_lt
    change (u * swap b c) a < (u * swap b c) c at hv
    rwa [ha, hc] at hv
  · intro j haj hjc hjb
    have hj : (u * swap b c) j = u j := by
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hjb hjc.ne]
    have hg := ((upwardSwap_iff_gap (u * swap b c) (a, c)).mp h).2.2 j haj hjc
    change ¬((u * swap b c) a < (u * swap b c) j ∧
      (u * swap b c) j < (u * swap b c) c) at hg
    rwa [ha, hc, hj] at hg

/-- An increasing common-left path forces the middle factorization to be increasing. -/
theorem upward_middle_of_left {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) (hfirst : UpwardSwap u (a, c))
    (hsecond : UpwardSwap (u * swap a c) (a, b)) :
    UpwardSwap u (a, b) ∧ UpwardSwap (u * swap a b) (b, c) := by
  have hac := lt_trans hab hbc
  have hva := hfirst.value_lt
  have hgap1 := ((upwardSwap_iff_gap u (a, c)).mp hfirst).2.2
  obtain ⟨hvcb, hgap2⟩ := left_second_data u a b c hab hbc hsecond
  constructor
  · apply (upwardSwap_iff_gap u (a, b)).mpr
    refine ⟨hab, lt_trans hva hvcb, ?_⟩
    intro j haj hjb hbetween
    rcases lt_trichotomy (u j) (u c) with hjv | hjeq | hvj
    · exact hgap1 j haj (lt_trans hjb hbc) ⟨hbetween.1, hjv⟩
    · have hjc : j = c := u.injective hjeq
      subst j
      exact (not_lt_of_gt hbc) hjb
    · exact hgap2 j haj hjb ⟨hvj, hbetween.2⟩
  · have hb : (u * swap a b) b = u a := by simp only [Perm.mul_apply, swap_apply_right]
    have hc : (u * swap a b) c = u c := by
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hac.ne.symm hbc.ne.symm]
    apply (upwardSwap_iff_gap (u * swap a b) (b, c)).mpr
    refine ⟨hbc, ?_, ?_⟩
    · change (u * swap a b) b < (u * swap a b) c
      rwa [hb, hc]
    · intro j hbj hjc hbetween
      have hj : (u * swap a b) j = u j := by
        simp only [Perm.mul_apply,
          swap_apply_of_ne_of_ne (lt_trans hab hbj).ne.symm hbj.ne.symm]
      change (u * swap a b) b < (u * swap a b) j ∧
        (u * swap a b) j < (u * swap a b) c at hbetween
      rw [hb, hc, hj] at hbetween
      exact hgap1 j (lt_trans hab hbj) hjc hbetween

/-- An increasing common-right path forces the middle factorization to be increasing. -/
theorem upward_middle_of_right {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) (hfirst : UpwardSwap u (b, c))
    (hsecond : UpwardSwap (u * swap b c) (a, c)) :
    UpwardSwap u (a, b) ∧ UpwardSwap (u * swap a b) (b, c) := by
  have hac := lt_trans hab hbc
  have hvbc := hfirst.value_lt
  have hgap1 := ((upwardSwap_iff_gap u (b, c)).mp hfirst).2.2
  obtain ⟨hvab, hgap2⟩ := right_second_data u a b c hab hbc hsecond
  constructor
  · apply (upwardSwap_iff_gap u (a, b)).mpr
    refine ⟨hab, hvab, ?_⟩
    intro j haj hjb hbetween
    exact hgap2 j haj (lt_trans hjb hbc) hjb.ne hbetween
  · have hb : (u * swap a b) b = u a := by simp only [Perm.mul_apply, swap_apply_right]
    have hc : (u * swap a b) c = u c := by
      simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hac.ne.symm hbc.ne.symm]
    apply (upwardSwap_iff_gap (u * swap a b) (b, c)).mpr
    refine ⟨hbc, ?_, ?_⟩
    · change (u * swap a b) b < (u * swap a b) c
      rw [hb, hc]
      exact lt_trans hvab hvbc
    · intro j hbj hjc hbetween
      have hj : (u * swap a b) j = u j := by
        simp only [Perm.mul_apply,
          swap_apply_of_ne_of_ne (lt_trans hab hbj).ne.symm hbj.ne.symm]
      change (u * swap a b) b < (u * swap a b) j ∧
        (u * swap a b) j < (u * swap a b) c at hbetween
      rw [hb, hc, hj] at hbetween
      rcases lt_trichotomy (u j) (u b) with hjv | hjeq | hvj
      · exact hgap2 j (lt_trans hab hbj) hjc hbj.ne.symm ⟨hbetween.1, hjv⟩
      · have hjb : j = b := u.injective hjeq
        subst j
        exact (lt_irrefl b) hbj
      · exact hgap1 j hbj hjc ⟨hvj, hbetween.2⟩

/-- The middle path exists exactly when one of the other two factorizations is increasing. -/
theorem upward_diamond_iff {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c) :
    (UpwardSwap u (a, b) ∧ UpwardSwap (u * swap a b) (b, c)) ↔
      (UpwardSwap u (a, c) ∧ UpwardSwap (u * swap a c) (a, b)) ∨
      (UpwardSwap u (b, c) ∧ UpwardSwap (u * swap b c) (a, c)) := by
  constructor
  · rintro ⟨hfirst, hsecond⟩
    have hne : u b ≠ u c := fun h => hbc.ne (u.injective h)
    rcases lt_or_gt_of_ne hne with hv | hv
    · exact Or.inr (upward_diamond_right u a b c hab hbc hfirst hsecond hv)
    · exact Or.inl (upward_diamond_left u a b c hab hbc hfirst hsecond hv)
  · rintro (h | h)
    · exact upward_middle_of_left u a b c hab hbc h.1 h.2
    · exact upward_middle_of_right u a b c hab hbc h.1 h.2

/-- The common-left and common-right increasing paths cannot both occur. -/
theorem upward_diamond_exclusive {n : ℕ} (u : Perm (Fin n)) (a b c : Fin n)
    (hab : a < b) (hbc : b < c)
    (hl : UpwardSwap u (a, c) ∧ UpwardSwap (u * swap a c) (a, b))
    (hr : UpwardSwap u (b, c) ∧ UpwardSwap (u * swap b c) (a, c)) : False := by
  have hleft := (left_second_data u a b c hab hbc hl.2).1
  exact (not_lt_of_gt hr.1.value_lt) hleft

end Schubert.FinPermutation
