import SchubertSandwich.PolynomialSystems.Roadmaps.OrderedSturmJumpsSum
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmJump
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.FieldTheory.Separable

/-! # Signed polynomial queries on a root-free interval boundary -/

namespace PolynomialSystems

open Filter Polynomial Set
open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def orderedSturmRoots (p q : Polynomial K) : Finset K := by
  classical
  exact (sturmSeq p q).toFinset.biUnion fun f => f.roots.toFinset

omit [IsStrictOrderedRing K] in
private theorem mem_orderedSturmRoots {p q : Polynomial K} {t : K} :
    t ∈ orderedSturmRoots p q ↔ ∃ f ∈ sturmSeq p q, f.eval t = 0 := by
  classical
  simp only [orderedSturmRoots, Finset.mem_biUnion, List.mem_toFinset, Multiset.mem_toFinset]
  exact exists_congr fun f => and_congr_right fun hf => mem_roots (ne_zero_of_mem_sturmSeq hf)

/-- The endpoint signs agree on an ordered-field interval with no root. -/
theorem ordered_polynomial_sign_eq_of_root_free [IsRealClosed K]
    (hK : RealAlgebraicSets.HasQuadraticFactors K) {p : Polynomial K} {a b : K}
    (hab : a ≤ b) (h : ∀ t ∈ Icc a b, p.eval t ≠ 0) :
    orderedEvaluationSign (p.eval a) = orderedEvaluationSign (p.eval b) := by
  have ha := h a ⟨le_rfl, hab⟩
  have hb := h b ⟨hab, le_rfl⟩
  have hp : p ≠ 0 := fun h => ha (by simp [h])
  have he := RealAlgebraicSets.eval_mul_pos_of_no_root_between hK hp hab h
  rcases lt_or_gt_of_ne ha with ha | ha <;> rcases lt_or_gt_of_ne hb with hb | hb
  · rw [orderedEvaluationSign_neg ha, orderedEvaluationSign_neg hb]
  · exact (not_lt_of_gt (mul_neg_of_neg_of_pos ha hb) he).elim
  · exact (not_lt_of_gt (mul_neg_of_pos_of_neg ha hb) he).elim
  · rw [orderedEvaluationSign_pos ha, orderedEvaluationSign_pos hb]

private theorem orderedSturmVariation_eq_of_root_free [IsRealClosed K]
    (hK : RealAlgebraicSets.HasQuadraticFactors K) {p q : Polynomial K} {a b : K}
    (hab : a ≤ b) (h : ∀ t ∈ Icc a b, t ∉ orderedSturmRoots p q) :
    orderedSturmVariation p q a = orderedSturmVariation p q b := by
  unfold orderedSturmVariation orderedSturmSignList
  congr 1
  apply List.map_congr_left
  intro f hf
  exact ordered_polynomial_sign_eq_of_root_free hK hab
    fun t ht hz => h t ht (mem_orderedSturmRoots.mpr ⟨f, hf, hz⟩)

/-- A finite signed remainder variation computes the sum over the distinct tested roots
between two endpoints off the roots of the chain. -/
theorem orderedSturmVariation_sub_eq_query [IsRealClosed K]
    (hK : RealAlgebraicSets.HasQuadraticFactors K) {p q g : Polynomial K} {a b : K}
    (hcop : IsCoprime p q) (hp : p ≠ 0) (hab : a ≤ b)
    (hza : ∀ f ∈ sturmSeq p q, f.eval a ≠ 0)
    (hzb : ∀ f ∈ sturmSeq p q, f.eval b ≠ 0)
    (hprod : ∀ t, p.eval t = 0 → q.eval t = p.derivative.eval t * g.eval t) :
    (orderedSturmVariation p q a : ℤ) - orderedSturmVariation p q b =
      ∑ t ∈ p.roots.toFinset with a < t ∧ t < b, if 0 < g.eval t then 1 else -1 := by
  classical
  let events := (orderedSturmRoots p q).filter fun t => a < t ∧ t < b
  let tested := p.roots.toFinset.filter fun t => a < t ∧ t < b
  have hinside (t : K) (ht : t ∈ events) : a < t ∧ t < b := (Finset.mem_filter.mp ht).2
  have htst (t : K) (ht : t ∈ tested) : p.eval t = 0 :=
    (mem_roots hp).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp ht).1)
  have hsubset : tested ⊆ events := by
    intro t ht
    exact Finset.mem_filter.mpr
      ⟨mem_orderedSturmRoots.mpr ⟨p, mem_sturmSeq_self hp, htst t ht⟩, (Finset.mem_filter.mp ht).2⟩
  have hflat {x y : K} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b)
      (hgap : ∀ t ∈ events, t < x ∨ y < t) : orderedSturmVariation p q x = orderedSturmVariation p q
        y := by
    apply orderedSturmVariation_eq_of_root_free hK hxy
    intro t ht hz
    obtain ⟨f, hf, he⟩ := mem_orderedSturmRoots.mp hz
    have hat : a < t := (hx.trans ht.1).lt_of_ne fun h => hza f hf (by simpa only [h] using he)
    have htb : t < b := (ht.2.trans hy).lt_of_ne fun h => hzb f hf (by simpa only [h] using he)
    cases hgap t (Finset.mem_filter.mpr ⟨hz, hat, htb⟩) with
    | inl h => exact (not_lt_of_ge ht.1) h
    | inr h => exact (not_lt_of_ge ht.2) h
  calc
    _ = ∑ t ∈ events, orderedSturmQueryWeight p g t :=
      ordered_finite_jumps_sum (fun t => orderedSturmVariation p q t) (orderedSturmQueryWeight p g)
        events hab hinside
        (fun hx hxy hy hg => congrArg (fun n : ℕ => (n : ℤ)) (hflat hx hxy hy hg))
        (fun t _ => orderedSturmVariation_local_jump hcop hp (hprod t))
    _ = ∑ t ∈ tested, orderedSturmQueryWeight p g t := by
      symm
      apply Finset.sum_subset hsubset
      intro t ht hnot
      have hne : p.eval t ≠ 0 := fun he => hnot
        (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he), hinside t ht⟩)
      simp [orderedSturmQueryWeight, hne]
    _ = _ := Finset.sum_congr rfl fun t ht => ite_eq_left (htst t ht)

/-- The eventual sign at positive infinity is the leading coefficient sign. -/
theorem eventually_ordered_eval_sign_atTop {p : Polynomial K} (hp : p ≠ 0) :
    ∀ᶠ t in atTop, orderedEvaluationSign (p.eval t) = orderedEvaluationSign p.leadingCoeff := by
  let : TopologicalSpace K := Preorder.topology K
  let : OrderTopology K := ⟨rfl⟩
  have hc : p.reverse.eval 0 = p.leadingCoeff :=
    (coeff_zero_eq_eval_zero p.reverse).symm.trans (coeff_zero_reverse p)
  have hne : p.reverse.eval 0 ≠ 0 := by rw [hc]; exact leadingCoeff_ne_zero.mpr hp
  have hsign := (tendsto_inv_atTop_zero (𝕜 := K)).eventually (eventually_ordered_polynomial_sign
    hne)
  filter_upwards [eventually_gt_atTop (0 : K), hsign] with t ht hs
  let : Invertible t := invertibleOfNonzero ht.ne'
  have he : p.reverse.eval t⁻¹ * t ^ p.natDegree = p.eval t := by
    simpa only [eval₂_id, invOf_eq_inv] using eval₂_reverse_mul_pow (RingHom.id K) t p
  have hpower : 0 < t ^ p.natDegree := pow_pos ht _
  rw [hc] at hs
  apply Eq.trans _ hs
  rcases lt_trichotomy (p.reverse.eval t⁻¹) 0 with h | h | h
  · rw [orderedEvaluationSign_neg h, ← he, orderedEvaluationSign_neg (mul_neg_of_neg_of_pos h
      hpower)]
  · rw [← he, h, zero_mul]
  · rw [orderedEvaluationSign_pos h, ← he, orderedEvaluationSign_pos (mul_pos h hpower)]

/-- At negative infinity, an odd degree reverses the leading coefficient sign. -/
theorem eventually_ordered_eval_sign_atBot {p : Polynomial K} (hp : p ≠ 0) :
    ∀ᶠ t in atBot, orderedEvaluationSign (p.eval t) =
      orderedEvaluationSign ((-1) ^ p.natDegree * p.leadingCoeff) := by
  have h : p.comp (-X) ≠ 0 := fun hz => hp (comp_neg_X_eq_zero_iff.mp hz)
  have he := (tendsto_neg_atBot_atTop (G := K)).eventually (eventually_ordered_eval_sign_atTop h)
  simpa [Polynomial.eval_comp] using he

/-- The signed query over all roots is the variation at minus infinity minus
the variation at plus infinity, computed from degrees and leading coefficients. -/
theorem ordered_sturm_query [IsRealClosed K] (hK : RealAlgebraicSets.HasQuadraticFactors K)
    {p q g : Polynomial K} (hcop : IsCoprime p q) (hp : p ≠ 0)
    (hprod : ∀ t, p.eval t = 0 → q.eval t = p.derivative.eval t * g.eval t) :
    (signVariation ((sturmSeq p q).map fun f =>
        orderedEvaluationSign ((-1) ^ f.natDegree * f.leadingCoeff)) : ℤ) -
      signVariation ((sturmSeq p q).map fun f => orderedEvaluationSign f.leadingCoeff) =
      ∑ t ∈ p.roots.toFinset, if 0 < g.eval t then 1 else -1 := by
  classical
  have hleft : ∀ᶠ a : K in atBot, ∀ t ∈ orderedSturmRoots p q, a < t :=
    (orderedSturmRoots p q).eventually_all.mpr fun t _ => eventually_lt_atBot t
  have hright : ∀ᶠ b : K in atTop, ∀ t ∈ orderedSturmRoots p q, t < b :=
    (orderedSturmRoots p q).eventually_all.mpr fun t _ => eventually_gt_atTop t
  have hsignLeft : ∀ᶠ a : K in atBot, ∀ f ∈ sturmSeq p q,
      orderedEvaluationSign (f.eval a) = orderedEvaluationSign ((-1) ^ f.natDegree *
        f.leadingCoeff) := by
    have h := (sturmSeq p q).toFinset.eventually_all.mpr fun f hf =>
      eventually_ordered_eval_sign_atBot (ne_zero_of_mem_sturmSeq (List.mem_toFinset.mp hf))
    simpa only [List.mem_toFinset] using h
  have hsignRight : ∀ᶠ b : K in atTop, ∀ f ∈ sturmSeq p q,
      orderedEvaluationSign (f.eval b) = orderedEvaluationSign f.leadingCoeff := by
    have h := (sturmSeq p q).toFinset.eventually_all.mpr fun f hf =>
      eventually_ordered_eval_sign_atTop (ne_zero_of_mem_sturmSeq (List.mem_toFinset.mp hf))
    simpa only [List.mem_toFinset] using h
  obtain ⟨a, ha, ha', has⟩ := ((eventually_lt_atBot (0 : K)).and (hleft.and hsignLeft)).exists
  obtain ⟨b, hb, hb', hbs⟩ := ((eventually_gt_atTop (0 : K)).and (hright.and hsignRight)).exists
  have hza (f : Polynomial K) (hf : f ∈ sturmSeq p q) : f.eval a ≠ 0 := fun hz =>
    lt_irrefl a (ha' a (mem_orderedSturmRoots.mpr ⟨f, hf, hz⟩))
  have hzb (f : Polynomial K) (hf : f ∈ sturmSeq p q) : f.eval b ≠ 0 := fun hz =>
    lt_irrefl b (hb' b (mem_orderedSturmRoots.mpr ⟨f, hf, hz⟩))
  have hsum := orderedSturmVariation_sub_eq_query hK hcop hp (ha.le.trans hb.le) hza hzb hprod
  have hall : p.roots.toFinset.filter (fun t => a < t ∧ t < b) = p.roots.toFinset := by
    apply Finset.filter_eq_self.mpr
    intro t ht
    have hz : t ∈ orderedSturmRoots p q := mem_orderedSturmRoots.mpr ⟨p, mem_sturmSeq_self hp,
      (mem_roots hp).mp (Multiset.mem_toFinset.mp ht)⟩
    exact ⟨ha' t hz, hb' t hz⟩
  simpa only [hall, orderedSturmVariation, orderedSturmSignList,
    List.map_congr_left has, List.map_congr_left hbs] using hsum

/-- For a separable polynomial and a coprime test polynomial, the signed root
count is given by the Sturm chain initialized with the derivative times the test. -/
theorem ordered_sturm_query_separable [IsRealClosed K] (hK : RealAlgebraicSets.HasQuadraticFactors
    K)
    {p g : Polynomial K} (hp : p ≠ 0) (hs : p.Separable)
    (hcop : IsCoprime p g) :
    (signVariation ((sturmSeq p (p.derivative * g)).map fun f =>
        orderedEvaluationSign ((-1) ^ f.natDegree * f.leadingCoeff)) : ℤ) -
      signVariation ((sturmSeq p (p.derivative * g)).map fun f =>
        orderedEvaluationSign f.leadingCoeff) =
      ∑ t ∈ p.roots.toFinset, if 0 < g.eval t then 1 else -1 :=
  ordered_sturm_query hK (IsCoprime.mul_right hs hcop) hp fun _ _ => eval_mul

end

end PolynomialSystems
