import SchubertSandwich.RealAlgebraicSets.Roadmaps.PolynomialRootSeparation

/-! # Polynomial intermediate values over the real algebraic tower

Linear factors can reverse sign only at their roots, and irreducible
quadratics remain positive after making them monic. This gives the
intermediate value step without topological compactness of intervals
in a non-Archimedean field.
-/

namespace RealAlgebraicSets

open Polynomial Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- A nonzero polynomial has equal nonzero signs at the endpoints of an
interval in which it has no roots. -/
theorem eval_mul_pos_of_no_root_between (hK : HasQuadraticFactors K)
    {p : Polynomial K} (hp : p ≠ 0) {a b : K} (hab : a ≤ b)
    (hfree : ∀ r ∈ Icc a b, ¬p.IsRoot r) : 0 < p.eval a * p.eval b := by
  induction hn : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hzero : p.natDegree = 0
    · have hlead : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
      have hex (x : K) : p.eval x = p.leadingCoeff := by
        conv_lhs => rw [eq_C_of_natDegree_eq_zero hzero, eval_C]
        simp only [leadingCoeff, hzero]
      rw [hex a, hex b, ← pow_two]
      exact sq_pos_of_ne_zero hlead
    obtain ⟨q, hm, hqi, r, hr⟩ :=
      p.exists_monic_irreducible_factor (not_isUnit_of_natDegree_pos _ (Nat.pos_of_ne_zero hzero))
    have hr₀ : r ≠ 0 := by rintro rfl; simp at hr; exact hp hr
    have hqpos := hqi.natDegree_pos
    have hrdeg : r.natDegree < n := by
      have hsum : n = q.natDegree + r.natDegree := by
        rw [← hn, hr, natDegree_mul hqi.ne_zero hr₀]
      omega
    have hR : 0 < r.eval a * r.eval b :=
      ih _ hrdeg hr₀ (fun t ht hroot => hfree t ht (by simp [IsRoot, hr, hroot.eq_zero])) rfl
    have hqdeg : q.natDegree = 1 ∨ q.natDegree = 2 := by
      have hqcap := hK q hqi
      omega
    have hQ : 0 < q.eval a * q.eval b := by
      rcases hqdeg with hq₁ | hq₂
      · let t := -q.coeff 0
        have hlin : q = X - C t := (hm.eq_X_add_C hq₁).trans (by simp [t])
        have hroot : p.IsRoot t := by simp [IsRoot, hr, hlin]
        have hnot : t ∉ Icc a b := fun ht => hfree t ht hroot
        have hout : t < a ∨ b < t := by
          by_contra! h
          exact hnot ⟨h.1, h.2⟩
        rw [hlin, eval_sub, eval_sub, eval_X, eval_X, eval_C, eval_C]
        exact hout.elim (fun ht => mul_pos (sub_pos.mpr ht) (sub_pos.mpr (ht.trans_le hab)))
          (fun ht => mul_pos_of_neg_of_neg (sub_neg.mpr (hab.trans_lt ht)) (sub_neg.mpr ht))
      · obtain ⟨c, hc, hbound⟩ := exists_quadratic_eval_lower_bound (RingHom.id K) hm hqi hq₂
        have hpos (t : K) : 0 < q.eval t :=
          hc.trans_le (by simpa only [RingHom.id_apply, eval₂_id] using hbound t)
        exact mul_pos (hpos a) (hpos b)
    rw [hr, eval_mul, eval_mul]
    calc
      0 < (q.eval a * q.eval b) * (r.eval a * r.eval b) := mul_pos hQ hR
      _ = _ := by ring

/-- Opposite polynomial signs at two ordered endpoints force an interior root. -/
theorem exists_poly_root_of_eval_mul_neg (hK : HasQuadraticFactors K)
    {p : Polynomial K} {a b : K} (hab : a ≤ b) (h : p.eval a * p.eval b < 0) :
    ∃ r ∈ Ioo a b, p.IsRoot r := by
  have hp : p ≠ 0 := by rintro rfl; simp at h
  have ha : ¬ p.IsRoot a := by intro hroot; simp [hroot.eq_zero] at h
  have hb : ¬ p.IsRoot b := by intro hroot; simp [hroot.eq_zero] at h
  by_contra! hnone
  have hfree (t : K) (ht : t ∈ Icc a b) : ¬p.IsRoot t := by
    rcases eq_or_lt_of_le ht.1 with he | hl
    · exact he ▸ ha
    rcases eq_or_lt_of_le ht.2 with he | hu
    · exact he.symm ▸ hb
    · exact hnone t ⟨hl, hu⟩
  exact (not_lt_of_gt (eval_mul_pos_of_no_root_between hK hp hab hfree)) h

end RealAlgebraicSets
