import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmQuery

/-! # Rolle's step between consecutive roots over a real closed field -/
namespace PolynomialSystems

open Filter Polynomial Set
open scoped Topology

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- The derivative vanishes between consecutive roots of a separable polynomial.
Its endpoint signs are opposite because the polynomial keeps its sign between
the two roots. -/
theorem exists_derivative_root_between_adjacent (hK : RealAlgebraicSets.HasQuadraticFactors K)
    {p : Polynomial K} (hp : p.Separable) {a b : K} (hab : a < b)
    (ha : p.IsRoot a) (hb : p.IsRoot b) (hgap : ∀ x ∈ Ioo a b, ¬p.IsRoot x) :
    ∃ x ∈ Ioo a b, p.derivative.IsRoot x := by
  let : TopologicalSpace K := Preorder.topology K
  let : OrderTopology K := ⟨rfl⟩
  have hpa : p.derivative.eval a ≠ 0 :=
    (coprime_eval_disjoint hp a).resolve_left (fun h => h ha)
  have hpb : p.derivative.eval b ≠ 0 :=
    (coprime_eval_disjoint hp b).resolve_left (fun h => h hb)
  obtain ⟨l₁, u₁, ha₁, h₁⟩ := (eventually_ordered_simpleRoot_sign ha hpa).exists_Ioo_subset
  obtain ⟨l₂, u₂, hb₂, h₂⟩ := (eventually_ordered_simpleRoot_sign hb hpb).exists_Ioo_subset
  obtain ⟨m, ham, hmb⟩ := exists_between hab
  obtain ⟨s, has, hs⟩ := exists_between (lt_min ham ha₁.2)
  obtain ⟨t, ht, htb⟩ := exists_between (max_lt hmb hb₂.1)
  have hsm : s < m := hs.trans_le (min_le_left _ _)
  have hmt : m < t := (le_max_left _ _).trans_lt ht
  have hst := hsm.trans hmt
  have hsa := (h₁ ⟨ha₁.1.trans has, hs.trans_le (min_le_right _ _)⟩).2 has
  have htb' := (h₂ ⟨(le_max_right _ _).trans_lt ht, htb.trans hb₂.2⟩).1 htb
  have hsEq := ordered_polynomial_sign_eq_of_root_free hK (p := p) hst.le
    (fun x hx => hgap x ⟨has.trans_le hx.1, hx.2.trans_lt htb⟩)
  have hsides := decide_eq_decide.mp (Option.some.inj ((hsa.symm.trans hsEq).trans htb'))
  have hmul : p.derivative.eval a * p.derivative.eval b < 0 := by
    rcases lt_or_gt_of_ne hpa with hna | hpa
    · have hnb : ¬p.derivative.eval b < 0 := hna.not_gt ∘ hsides.mpr
      exact mul_neg_of_neg_of_pos hna ((not_lt.mp hnb).lt_of_ne hpb.symm)
    · have hnb : p.derivative.eval b < 0 := hsides.mp hpa
      exact mul_neg_of_pos_of_neg hpa hnb
  exact RealAlgebraicSets.exists_poly_root_of_eval_mul_neg hK hab.le hmul

end PolynomialSystems
