import SchubertSandwich.PolynomialSystems.Elimination.CauchyRootBound
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmRolle
import SchubertSandwich.PolynomialSystems.Elimination.OrderedSturmSquarefree

/-! # Sampling all univariate sign cells over ordered real closed fields -/
namespace PolynomialSystems

open Finset Polynomial Set
open scoped Interval

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

noncomputable section

/-- The roots of this polynomial include every real root of p, a point
between consecutive real roots of p, and a point in each exterior interval. -/
def orderedSamplingPolynomial (p : Polynomial K) : Polynomial K :=
  let q := squarefreeQueryPolynomial p
  let d := if q.derivative = 0 then 1 else q.derivative
  let h := cauchyRootBound q
  q * d * (X - C h) * (X + C h)

/-- A nonzero polynomial gives a nonzero sampling polynomial. -/
theorem orderedSamplingPolynomial_ne_zero {p : Polynomial K} (hp : p ≠ 0) :
    orderedSamplingPolynomial p ≠ 0 := by
  have hq := squarefreeQueryPolynomial_ne_zero hp
  unfold orderedSamplingPolynomial
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero hq ?_) (X_sub_C_ne_zero _)) (X_add_C_ne_zero _)
  split_ifs with h
  · exact one_ne_zero
  · exact h

/-- Any ordered sign profile of factors of p occurs at a root of its
sampling polynomial. -/
theorem exists_ordered_sign_sample_of_dvd [IsRealClosed K]
    (hK : RealAlgebraicSets.HasQuadraticFactors K) {ι : Type*} {p : Polynomial K} (hp : p ≠ 0)
    (f : ι → Polynomial K) (hf : ∀ i, f i ∣ p) (x : K) :
    ∃ y : K, (orderedSamplingPolynomial p).IsRoot y ∧
      ∀ i, orderedEvaluationSign ((f i).eval y) = orderedEvaluationSign ((f i).eval x) := by
  classical
  let q := squarefreeQueryPolynomial p
  let h := cauchyRootBound q
  have hq : q ≠ 0 := squarefreeQueryPolynomial_ne_zero hp
  have hbound {z : K} (hz : q.IsRoot z) : -h < z ∧ z < h :=
    abs_lt.mp (abs_lt_cauchyRootBound_of_isRoot hq hz)
  have hsample {y : K} (hy : (orderedSamplingPolynomial p).IsRoot y)
      (hcell : ∀ t ∈ [[y, x]], ¬q.IsRoot t) :
      ∃ y : K, (orderedSamplingPolynomial p).IsRoot y ∧
        ∀ i, orderedEvaluationSign ((f i).eval y) = orderedEvaluationSign ((f i).eval x) := by
    refine ⟨y, hy, fun i => ?_⟩
    have hfree (t : K) (ht : t ∈ [[y, x]]) : (f i).eval t ≠ 0 := by
      intro hz
      obtain ⟨g, hg⟩ := hf i
      exact hcell t ht ((isRoot_squarefreeQueryPolynomial_iff hp t).mpr (by simp [IsRoot, hg, hz]))
    rcases le_total y x with hl | hr
    · exact ordered_polynomial_sign_eq_of_root_free hK hl (by rwa [uIcc_of_le hl] at hfree)
    · exact (ordered_polynomial_sign_eq_of_root_free hK hr (by rwa [uIcc_of_ge hr] at hfree)).symm
  by_cases hx : q.IsRoot x
  · refine ⟨x, ?_, fun _ => rfl⟩
    have hz : (squarefreeQueryPolynomial p).eval x = 0 := hx
    simp only [orderedSamplingPolynomial, IsRoot, eval_mul, hz, zero_mul]
  let L := q.roots.toFinset.filter fun z => z < x
  let R := q.roots.toFinset.filter fun z => x < z
  have hL (t : K) : t ∈ L ↔ q.IsRoot t ∧ t < x := by
    simp only [L, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hq]
  have hR (t : K) : t ∈ R ↔ q.IsRoot t ∧ x < t := by
    simp only [R, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hq]
  by_cases hl : L.Nonempty
  · by_cases hr : R.Nonempty
    · let a := L.max' hl
      let b := R.min' hr
      have ha := (hL a).mp (L.max'_mem hl)
      have hb := (hR b).mp (R.min'_mem hr)
      have hgap (t : K) (ht : t ∈ Ioo a b) : ¬q.IsRoot t := by
        intro hz
        rcases lt_trichotomy t x with hlt | he | hgt
        · exact (not_le_of_gt ht.1) (L.le_max' t ((hL t).mpr ⟨hz, hlt⟩))
        · exact hx (he ▸ hz)
        · exact (not_le_of_gt ht.2) (R.min'_le t ((hR t).mpr ⟨hz, hgt⟩))
      obtain ⟨y, hy, hyder⟩ := exists_derivative_root_between_adjacent hK
        (separable_squarefreeQueryPolynomial hp) (ha.2.trans hb.2) ha.1 hb.1 hgap
      have hqder : q.derivative ≠ 0 :=
        fun hz => (coprime_eval_disjoint
          (show q.Separable from separable_squarefreeQueryPolynomial hp) a).elim
          (fun hd => hd ha.1) (fun hd => hd (by rw [hz, eval_zero]))
      apply hsample (y := y)
      · have hz : (squarefreeQueryPolynomial p).derivative.eval y = 0 := hyder
        have hnz : (squarefreeQueryPolynomial p).derivative ≠ 0 := hqder
        simp only [orderedSamplingPolynomial, IsRoot, eval_mul, ite_eq_right hnz, hz, mul_zero,
          zero_mul]
      · intro t ht
        change min y x ≤ t ∧ t ≤ max y x at ht
        exact hgap t ⟨(lt_min hy.1 ha.2).trans_le ht.1, ht.2.trans_lt (max_lt hy.2 hb.2)⟩
    · apply hsample (y := h)
      · simp only [orderedSamplingPolynomial, IsRoot, h, q, eval_mul, eval_sub, eval_X, eval_C,
          sub_self, mul_zero, zero_mul]
      · intro t ht hz
        change min h x ≤ t ∧ t ≤ max h x at ht
        have htx : x ≤ t := by
          rcases le_total x h with hxh | hhx
          · simpa only [min_eq_right hxh] using ht.1
          · have hht : h ≤ t := by simpa only [min_eq_left hhx] using ht.1
            exact (not_le_of_gt (hbound hz).2 hht).elim
        have hxt : x < t := lt_of_le_of_ne htx (fun hh => hx (hh.symm ▸ hz))
        exact hr ⟨t, (hR t).mpr ⟨hz, hxt⟩⟩
  · apply hsample (y := -h)
    · simp only [orderedSamplingPolynomial, IsRoot, h, q, eval_mul, eval_add, eval_X, eval_C,
        neg_add_cancel, mul_zero]
    · intro t ht hz
      change min (-h) x ≤ t ∧ t ≤ max (-h) x at ht
      have htx : t ≤ x := by
        rcases le_total (-h) x with hhx | hxh
        · simpa only [max_eq_right hhx] using ht.2
        · have hth : t ≤ -h := by simpa only [max_eq_left hxh] using ht.2
          exact (not_le_of_gt (hbound hz).1 hth).elim
      have hxt : t < x := lt_of_le_of_ne htx (fun hh => hx (hh ▸ hz))
      exact hl ⟨t, (hL t).mpr ⟨hz, hxt⟩⟩

end

end PolynomialSystems
