import SchubertSandwich.CompactIncidence.EvaluationCoordinates

/-! # The endpoint identifications on the polar source cube -/

noncomputable section

namespace CompactIncidence

open Set Schubert.FinPermutation

/-- Two representatives in the closed unit interval differ only at its
endpoints if they have the same phase. -/
theorem unitAddCircle_coe_eq_iff_endpoints {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    (x : UnitAddCircle) = (y : UnitAddCircle) ↔
      x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) := by
  constructor
  · intro h
    have hzero : ((x - y : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, h, sub_self]
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hzero
    have hkxy : (k : ℝ) = x - y := by simpa only [zsmul_eq_mul, mul_one] using hk
    have hlo : (-1 : ℤ) ≤ k := by exact_mod_cast (show (-1 : ℝ) ≤ k by linarith [hx.1, hy.2])
    have hhi : k ≤ 1 := by exact_mod_cast (show (k : ℝ) ≤ 1 by linarith [hx.2, hy.1])
    have hdisj : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hdisj with rfl | rfl | rfl
    · exact Or.inr (Or.inl ⟨by norm_num at hkxy; linarith [hx.1, hy.2],
        by norm_num at hkxy; linarith [hx.1, hy.2]⟩)
    · exact Or.inl (by norm_num at hkxy; linarith)
    · exact Or.inr (Or.inr ⟨by norm_num at hkxy; linarith [hx.2, hy.1],
        by norm_num at hkxy; linarith [hx.2, hy.1]⟩)
  · have hone : ((1 : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨1, by norm_num⟩
    rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (AddCircle.coe_zero _).trans hone.symm
    · exact hone.trans (AddCircle.coe_zero _).symm

/-- Wrapping the closed cube keeps every radius and identifies precisely the
angular endpoints. -/
theorem wrapSchubertSource_eq_iff_seams {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (x y : Fin (2 * (n * n)) → ℝ)
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) :
    wrapSchubertSource u v w hb x hx = wrapSchubertSource u v w hb y hy ↔
      (∀ i : Fin (2 * (n * n)), i.val < n * (n - 1) → x i = y i) ∧
      ∀ i : Fin (2 * (n * n)), n * (n - 1) ≤ i.val →
        x i = y i ∨ (x i = 0 ∧ y i = 1) ∨ (x i = 1 ∧ y i = 0) := by
  let words := schubertWords u v w
  let e := (sourceIndexEquiv words).trans (finCongr (schubertWords_dimension u v w hb))
  have hr (i : Fin words.size) : (e (.inl i)).val < n * (n - 1) :=
    (schubertSource_radial_iff u v w hb _).mp ⟨i, rfl⟩
  have ha (i : Fin words.size ⊕ Fin n ⊕ Fin n) : n * (n - 1) ≤ (e (.inr i)).val := by
    apply Nat.le_of_not_gt
    intro h
    obtain ⟨j, hj⟩ := (schubertSource_radial_iff u v w hb _).mpr h
    cases e.injective hj
  have hphase (i : Fin (2 * (n * n))) := unitAddCircle_coe_eq_iff_endpoints
    ⟨hx.1 i, hx.2 i⟩ ⟨hy.1 i, hy.2 i⟩
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨j, rfl⟩ := (schubertSource_radial_iff u v w hb i).mpr hi
      exact congrArg (fun ω : PolarParameterSpace words => (ω.1 j : ℝ)) h
    · intro i hi
      obtain ⟨j, rfl⟩ := e.surjective i
      apply (hphase _).mp
      rcases j with j | (j | j | j)
      · exact (not_le_of_gt (hr j) hi).elim
      · exact congrArg (fun ω : PolarParameterSpace words => ω.2.1 j) h
      · exact congrArg (fun ω : PolarParameterSpace words => ω.2.2.1 j) h
      · exact congrArg (fun ω : PolarParameterSpace words => ω.2.2.2 j) h
  · rintro ⟨hrad, hangle⟩
    apply Prod.ext
    · funext j
      exact Subtype.ext (hrad (e (.inl j)) (hr j))
    apply Prod.ext
    · funext j
      exact (hphase _).mpr (hangle _ (ha (.inl j)))
    apply Prod.ext
    · funext j
      exact (hphase _).mpr (hangle _ (ha (.inr (.inl j))))
    · funext j
      exact (hphase _).mpr (hangle _ (ha (.inr (.inr j))))

end CompactIncidence
