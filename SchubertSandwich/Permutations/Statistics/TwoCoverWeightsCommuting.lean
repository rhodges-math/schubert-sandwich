import SchubertSandwich.Permutations.Statistics.TwoCoverWeightsFactors

/-! # Increasing paths on disjoint swaps

Swapping two disjoint position pairs preserves the endpoint ascents. If one moved
value could obstruct the opposite first step, a gap blocker at the other endpoint
would contradict one of the given covers. The common endpoint then determines
its second cover by inversion length.
-/

namespace Schubert.FinPermutation

open Equiv Equiv.Perm

/-- The two commuting orders of disjoint transpositions are simultaneously increasing. -/
theorem upward_disjoint_commute {n : ℕ} (u : Perm (Fin n)) (e f : Fin n × Fin n)
    (he : UpwardSwap u e) (hf : UpwardSwap (u * swap e.1 e.2) f)
    (h11 : e.1 ≠ f.1) (h12 : e.1 ≠ f.2) (h21 : e.2 ≠ f.1) (h22 : e.2 ≠ f.2) :
    UpwardSwap u f ∧ UpwardSwap (u * swap f.1 f.2) e := by
  have hevalue := he.value_lt
  have hegap := ((upwardSwap_iff_gap u e).mp he).2.2
  have hFleft : (u * swap e.1 e.2) f.1 = u f.1 := by
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne h11.symm h21.symm]
  have hFright : (u * swap e.1 e.2) f.2 = u f.2 := by
    simp only [Perm.mul_apply, swap_apply_of_ne_of_ne h12.symm h22.symm]
  have hEleft : (u * swap e.1 e.2) e.1 = u e.2 := by
    simp only [Perm.mul_apply, swap_apply_left]
  have hEright : (u * swap e.1 e.2) e.2 = u e.1 := by
    simp only [Perm.mul_apply, swap_apply_right]
  have hFvalue : u f.1 < u f.2 := by
    have h := hf.value_lt
    rwa [hFleft, hFright] at h
  have hFgap (j : Fin n) (hl : f.1 < j) (hr : j < f.2) :
      ¬(u f.1 < (u * swap e.1 e.2) j ∧ (u * swap e.1 e.2) j < u f.2) := by
    have h := ((upwardSwap_iff_gap (u * swap e.1 e.2) f).mp hf).2.2 j hl hr
    rwa [hFleft, hFright] at h
  have hUF : UpwardSwap u f := by
    apply (upwardSwap_iff_gap u f).mpr
    refine ⟨hf.1, hFvalue, ?_⟩
    intro j hlj hjr hbetween
    by_cases hj1 : j = e.1
    · subst j
      rcases lt_or_gt_of_ne h22 with he2 | hf2
      · have h := hFgap e.2 (lt_trans hlj he.1) he2
        rw [hEright] at h
        exact h hbetween
      · have hn : ¬u e.2 < u f.2 := by
          intro hlt
          have h := hFgap e.1 hlj hjr
          rw [hEleft] at h
          exact h ⟨lt_trans hbetween.1 hevalue, hlt⟩
        have hne : u f.2 ≠ u e.2 := fun h => h22.symm (u.injective h)
        have hv : u f.2 < u e.2 := lt_of_le_of_ne (le_of_not_gt hn) hne
        exact hegap f.2 hjr hf2 ⟨hbetween.2, hv⟩
    · by_cases hj2 : j = e.2
      · subst j
        rcases lt_or_gt_of_ne h11 with he1 | hf1
        · have hn : ¬u f.1 < u e.1 := by
            intro hlt
            have h := hFgap e.2 hlj hjr
            rw [hEright] at h
            exact h ⟨hlt, lt_trans hevalue hbetween.2⟩
          have hne : u e.1 ≠ u f.1 := fun h => h11 (u.injective h)
          have hv : u e.1 < u f.1 := lt_of_le_of_ne (le_of_not_gt hn) hne
          exact hegap f.1 he1 hlj ⟨hv, hbetween.1⟩
        · have h := hFgap e.1 hf1 (lt_trans he.1 hjr)
          rw [hEleft] at h
          exact h hbetween
      · have hj : (u * swap e.1 e.2) j = u j := by
          simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hj1 hj2]
        have h := hFgap j hlj hjr
        rw [hj] at h
        exact h hbetween
  refine ⟨hUF, he.1, ?_⟩
  have hcomm : swap e.1 e.2 * swap f.1 f.2 = swap f.1 f.2 * swap e.1 e.2 := by
    apply (disjoint_swap_swap ?_).commute.eq
    simp_all [List.nodup_cons, he.1.ne, hf.1.ne]
  have hend : (u * swap f.1 f.2) * swap e.1 e.2 =
      (u * swap e.1 e.2) * swap f.1 f.2 := by
    simpa only [mul_assoc] using congrArg (fun T : Perm (Fin n) => u * T) hcomm.symm
  rw [hend]
  have h1 := he.2
  have h2 := hf.2
  have h3 := hUF.2
  omega

end Schubert.FinPermutation
