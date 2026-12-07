import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedPolynomialIVT
import SchubertSandwich.PolynomialSystems.Roadmaps.GermPolynomialSigns

/-! # Constant signs between consecutive roots -/

namespace PolynomialSystems

open Set Polynomial RealAlgebraicSets

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- A polynomial's sign is constant on an interval containing no root. -/
theorem signTestInField_of_no_root_between (hK : HasQuadraticFactors K)
    (p : Polynomial K) (a b : K) (hs : ∀ t ∈ uIcc a b, ¬ p.IsRoot t) (test : SignTest) :
    signTestInField test (p.eval a) ↔ signTestInField test (p.eval b) := by
  have hpa : p.eval a ≠ 0 := hs a left_mem_uIcc
  have hpb : p.eval b ≠ 0 := hs b right_mem_uIcc
  have hprod : ¬ p.eval a * p.eval b < 0 := by
    intro h
    rcases le_total a b with hab | hba
    · obtain ⟨t, ht, hp⟩ := exists_poly_root_of_eval_mul_neg hK hab h
      exact hs t (uIcc_of_le hab ▸ Ioo_subset_Icc_self ht) hp
    · have h' : p.eval b * p.eval a < 0 := by rwa [mul_comm]
      obtain ⟨t, ht, hp⟩ := exists_poly_root_of_eval_mul_neg hK hba h'
      exact hs t (uIcc_of_ge hba ▸ Ioo_subset_Icc_self ht) hp
  have hpos : 0 < p.eval a ↔ 0 < p.eval b := by
    constructor
    · intro ha
      by_contra! hneg
      exact hprod (mul_neg_of_pos_of_neg ha (lt_of_le_of_ne hneg hpb))
    · intro hb
      by_contra! hneg
      exact hprod (mul_neg_of_neg_of_pos (lt_of_le_of_ne hneg hpa) hb)
  have hneg : p.eval a < 0 ↔ p.eval b < 0 := by
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt (fun hz => h.not_gt (hpos.mpr hz))) hpb,
      fun h => lt_of_le_of_ne (le_of_not_gt (fun hz => h.not_gt (hpos.mp hz))) hpa⟩
  cases test <;> simp [signTestInField, hpos, hneg, hpa, hpb, Ne.symm hpa, Ne.symm hpb,
    le_iff_lt_or_eq]

end PolynomialSystems
