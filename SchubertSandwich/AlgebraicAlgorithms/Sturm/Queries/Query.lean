import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.FiniteJumps
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.Jump
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.FieldTheory.Separable

/-! # Signed polynomial queries on a root-free interval boundary -/

namespace PolynomialSystems

open Filter Polynomial Set
open scoped BigOperators

noncomputable section

private def sturmRoots (p q : Polynomial ℝ) : Finset ℝ := by
  classical
  exact (sturmSeq p q).toFinset.biUnion fun f => f.roots.toFinset

private theorem mem_sturmRoots {p q : Polynomial ℝ} {t : ℝ} :
    t ∈ sturmRoots p q ↔ ∃ f ∈ sturmSeq p q, f.eval t = 0 := by
  classical
  simp only [sturmRoots, Finset.mem_biUnion, List.mem_toFinset, Multiset.mem_toFinset]
  exact exists_congr fun f => and_congr_right fun hf => mem_roots (ne_zero_of_mem_sturmSeq hf)

private theorem sturmVariation_eq_of_root_free {p q : Polynomial ℝ} {a b : ℝ}
    (hab : a ≤ b) (h : ∀ t ∈ Icc a b, t ∉ sturmRoots p q) :
    sturmVariation p q a = sturmVariation p q b := by
  unfold sturmVariation sturmSignList
  congr 1
  apply List.map_congr_left
  intro f hf
  exact polynomial_sign_eq_of_root_free hab fun t ht hz => h t ht (mem_sturmRoots.mpr ⟨f, hf, hz⟩)

/-- A finite signed remainder variation computes the sum over the distinct tested roots
between two endpoints off the roots of the chain. -/
theorem sturmVariation_sub_eq_query {p q g : Polynomial ℝ} {a b : ℝ}
    (hcop : IsCoprime p q) (hp : p ≠ 0) (hab : a ≤ b)
    (hza : ∀ f ∈ sturmSeq p q, f.eval a ≠ 0)
    (hzb : ∀ f ∈ sturmSeq p q, f.eval b ≠ 0)
    (hprod : ∀ t, p.eval t = 0 → q.eval t = p.derivative.eval t * g.eval t) :
    (sturmVariation p q a : ℤ) - sturmVariation p q b =
      ∑ t ∈ p.roots.toFinset with a < t ∧ t < b, if 0 < g.eval t then 1 else -1 := by
  classical
  let events := (sturmRoots p q).filter fun t => a < t ∧ t < b
  let tested := p.roots.toFinset.filter fun t => a < t ∧ t < b
  have hinside (t : ℝ) (ht : t ∈ events) : a < t ∧ t < b := (Finset.mem_filter.mp ht).2
  have htst (t : ℝ) (ht : t ∈ tested) : p.eval t = 0 :=
    (mem_roots hp).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp ht).1)
  have hsubset : tested ⊆ events := by
    intro t ht
    exact Finset.mem_filter.mpr
      ⟨mem_sturmRoots.mpr ⟨p, mem_sturmSeq_self hp, htst t ht⟩, (Finset.mem_filter.mp ht).2⟩
  have hflat {x y : ℝ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b)
      (hgap : ∀ t ∈ events, t < x ∨ y < t) : sturmVariation p q x = sturmVariation p q y := by
    apply sturmVariation_eq_of_root_free hxy
    intro t ht hz
    obtain ⟨f, hf, he⟩ := mem_sturmRoots.mp hz
    have hat : a < t := (hx.trans ht.1).lt_of_ne fun h => hza f hf (by simpa only [h] using he)
    have htb : t < b := (ht.2.trans hy).lt_of_ne fun h => hzb f hf (by simpa only [h] using he)
    cases hgap t (Finset.mem_filter.mpr ⟨hz, hat, htb⟩) with
    | inl h => exact (not_lt_of_ge ht.1) h
    | inr h => exact (not_lt_of_ge ht.2) h
  calc
    _ = ∑ t ∈ events, sturmQueryWeight p g t :=
      finite_jumps_sum (fun t => sturmVariation p q t) (sturmQueryWeight p g) events hab hinside
        (fun hx hxy hy hg => congrArg (fun n : ℕ => (n : ℤ)) (hflat hx hxy hy hg))
        (fun t _ => sturmVariation_local_jump hcop hp (hprod t))
    _ = ∑ t ∈ tested, sturmQueryWeight p g t := by
      symm
      apply Finset.sum_subset hsubset
      intro t ht hnot
      have hne : p.eval t ≠ 0 := fun he => hnot
        (Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr he), hinside t ht⟩)
      simp [sturmQueryWeight, hne]
    _ = _ := Finset.sum_congr rfl fun t ht => ite_eq_left (htst t ht)

/-- The eventual sign at positive infinity is the leading coefficient sign. -/
theorem eventually_eval_sign_atTop {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∀ᶠ t in atTop, evaluationSign (p.eval t) = evaluationSign p.leadingCoeff := by
  rcases lt_or_gt_of_ne (leadingCoeff_ne_zero.mpr hp) with h | h
  · have hlead : ∀ᶠ t : ℝ in atTop, p.leadingCoeff * t ^ p.natDegree < 0 := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact mul_neg_of_neg_of_pos h (pow_pos ht _)
    filter_upwards [p.isEquivalent_atTop_lead.eventually_neg hlead] with t ht
    simp [evaluationSign, h.ne, ht.ne, h.not_gt, ht.not_gt]
  · have hlead : ∀ᶠ t : ℝ in atTop, 0 < p.leadingCoeff * t ^ p.natDegree := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact mul_pos h (pow_pos ht _)
    filter_upwards [p.isEquivalent_atTop_lead.eventually_pos hlead] with t ht
    simp [evaluationSign, h.ne', ht.ne', h, ht]

/-- At negative infinity, an odd degree reverses the leading coefficient sign. -/
theorem eventually_eval_sign_atBot {p : Polynomial ℝ} (hp : p ≠ 0) :
    ∀ᶠ t in atBot, evaluationSign (p.eval t) =
      evaluationSign ((-1) ^ p.natDegree * p.leadingCoeff) := by
  have h : p.comp (-X) ≠ 0 := fun hz => hp (comp_neg_X_eq_zero_iff.mp hz)
  have he := (tendsto_neg_atBot_atTop (G := ℝ)).eventually (eventually_eval_sign_atTop h)
  simpa [Polynomial.eval_comp] using he

/-- The signed query over all roots is the variation at minus infinity minus
the variation at plus infinity, computed from degrees and leading coefficients. -/
theorem sturm_query {p q g : Polynomial ℝ} (hcop : IsCoprime p q) (hp : p ≠ 0)
    (hprod : ∀ t, p.eval t = 0 → q.eval t = p.derivative.eval t * g.eval t) :
    (signVariation ((sturmSeq p q).map fun f =>
        evaluationSign ((-1) ^ f.natDegree * f.leadingCoeff)) : ℤ) -
      signVariation ((sturmSeq p q).map fun f => evaluationSign f.leadingCoeff) =
      ∑ t ∈ p.roots.toFinset, if 0 < g.eval t then 1 else -1 := by
  classical
  have hleft : ∀ᶠ a : ℝ in atBot, ∀ t ∈ sturmRoots p q, a < t :=
    (sturmRoots p q).eventually_all.mpr fun t _ => eventually_lt_atBot t
  have hright : ∀ᶠ b : ℝ in atTop, ∀ t ∈ sturmRoots p q, t < b :=
    (sturmRoots p q).eventually_all.mpr fun t _ => eventually_gt_atTop t
  have hsignLeft : ∀ᶠ a : ℝ in atBot, ∀ f ∈ sturmSeq p q,
      evaluationSign (f.eval a) = evaluationSign ((-1) ^ f.natDegree * f.leadingCoeff) := by
    have h := (sturmSeq p q).toFinset.eventually_all.mpr fun f hf =>
      eventually_eval_sign_atBot (ne_zero_of_mem_sturmSeq (List.mem_toFinset.mp hf))
    simpa only [List.mem_toFinset] using h
  have hsignRight : ∀ᶠ b : ℝ in atTop, ∀ f ∈ sturmSeq p q,
      evaluationSign (f.eval b) = evaluationSign f.leadingCoeff := by
    have h := (sturmSeq p q).toFinset.eventually_all.mpr fun f hf =>
      eventually_eval_sign_atTop (ne_zero_of_mem_sturmSeq (List.mem_toFinset.mp hf))
    simpa only [List.mem_toFinset] using h
  obtain ⟨a, ha, ha', has⟩ := ((eventually_lt_atBot (0 : ℝ)).and (hleft.and hsignLeft)).exists
  obtain ⟨b, hb, hb', hbs⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hright.and hsignRight)).exists
  have hza (f : Polynomial ℝ) (hf : f ∈ sturmSeq p q) : f.eval a ≠ 0 := fun hz =>
    lt_irrefl a (ha' a (mem_sturmRoots.mpr ⟨f, hf, hz⟩))
  have hzb (f : Polynomial ℝ) (hf : f ∈ sturmSeq p q) : f.eval b ≠ 0 := fun hz =>
    lt_irrefl b (hb' b (mem_sturmRoots.mpr ⟨f, hf, hz⟩))
  have hsum := sturmVariation_sub_eq_query hcop hp (ha.le.trans hb.le) hza hzb hprod
  have hall : p.roots.toFinset.filter (fun t => a < t ∧ t < b) = p.roots.toFinset := by
    apply Finset.filter_eq_self.mpr
    intro t ht
    have hz : t ∈ sturmRoots p q := mem_sturmRoots.mpr ⟨p, mem_sturmSeq_self hp,
      (mem_roots hp).mp (Multiset.mem_toFinset.mp ht)⟩
    exact ⟨ha' t hz, hb' t hz⟩
  simpa only [hall, sturmVariation, sturmSignList,
    List.map_congr_left has, List.map_congr_left hbs] using hsum

end

end PolynomialSystems
