import Mathlib.Algebra.Polynomial.BigOperators
import SchubertSandwich.PolynomialSystems.Roadmaps.QuantitativeQuotient

/-! # Coefficient-degree control in reducing monic power relations -/

namespace PolynomialSystems

open Finset MvPolynomial

variable {K σ : Type*} [Field K] [Fintype σ]

/-- Reducing a monomial by monic coordinate powers lowers its coordinate
degree one or more at each step. The degree in the coefficient parameter
is at most the initial coordinate degree times the tail parameter degree. -/
theorem exists_parameterNormalForm (I : Ideal (MvPolynomial σ (Polynomial K)))
    {D : σ → ℕ} {L : ℕ} (tail : σ → MvPolynomial σ (Polynomial K))
    (hdegree : ∀ i, (tail i).totalDegree < D i)
    (hcoeff : ∀ i e, ((tail i).coeff e).natDegree ≤ L)
    (hrelations : ∀ i, X i ^ D i + tail i ∈ I) (e : σ →₀ ℕ) :
    ∃ r : MvPolynomial σ (Polynomial K),
      (∀ f ∈ r.support, ∀ i, f i < D i) ∧
      (∀ f, (r.coeff f).natDegree ≤ L * e.degree) ∧
      monomial e 1 - r ∈ I := by
  classical
  induction hn : e.degree using Nat.strong_induction_on generalizing e with
  | h n ih =>
    by_cases hsmall : ∀ i, e i < D i
    · refine ⟨monomial e 1, ?_, ?_, by simp⟩
      · intro f hf
        have h := Finset.mem_singleton.mp (support_monomial_subset hf : f ∈ {e})
        subst f
        exact hsmall
      · intro f
        by_cases he : e = f <;> simp [coeff_monomial, he]
    push Not at hsmall
    obtain ⟨i, hi⟩ := hsmall
    let e' := e - Finsupp.single i (D i)
    have hsplit : e' + Finsupp.single i (D i) = e :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
    have hD : e'.degree + D i = n := by
      simpa only [map_add, Finsupp.degree_single, hn] using congrArg Finsupp.degree hsplit
    let s := (tail i).support
    have hsmall' (f : s) : (e' + f.val).degree < n := by
      have h : f.val.degree < D i := (le_totalDegree f.property).trans_lt (hdegree i)
      rw [map_add]
      exact (Nat.add_lt_add_left h _).trans_eq hD
    choose rem hsmallrem hcoeffrem hideal using
      fun f : s => ih (e' + f.val).degree (hsmall' f) (e' + f.val) rfl
    let a (f : s) := - (tail i).coeff f.val
    let r := ∑ f : s, C (a f) * rem f
    refine ⟨r, ?_, ?_, ?_⟩
    · intro u hu j
      by_contra! hj
      have hz (f : s) : (rem f).coeff u = 0 := by
        apply notMem_support_iff.mp
        exact fun hmem => (Nat.not_lt_of_ge hj) (hsmallrem f u hmem j)
      exact mem_support_iff.mp hu (by simp [r, coeff_C_mul, hz])
    · intro u
      rw [show r = ∑ f : s, C (a f) * rem f from rfl, coeff_sum]
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro f _
      have hbound : L + L * (e' + f.val).degree ≤ L * n := by
        rw [add_comm, ← Nat.mul_succ]
        exact Nat.mul_le_mul_left L (Nat.succ_le_of_lt (hsmall' f))
      rw [coeff_C_mul]
      refine Polynomial.natDegree_mul_le.trans ?_
      have ha : (a f).natDegree ≤ L := by simpa [a] using hcoeff i f.val
      exact (add_le_add ha (hcoeffrem f u)).trans (hn.symm ▸ hbound)
    · have hmul : monomial e' 1 * X i ^ D i = (monomial e 1 : MvPolynomial σ (Polynomial K)) := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, hsplit, mul_one]
      have htail : -(monomial e' 1 * tail i) = ∑ f : s, C (a f) * monomial (e' + f.val) 1 := by
        conv_lhs => rw [(tail i).as_sum]
        rw [mul_sum, ← sum_neg_distrib, ← Finset.sum_coe_sort (tail i).support]
        apply Finset.sum_congr rfl
        intro f _
        rw [monomial_mul_monomial, one_mul, ← map_neg,
          MvPolynomial.C_mul_monomial, mul_one]
      have hsum : (∑ f : s, C (a f) * monomial (e' + f.val) 1) - r ∈ I := by
        unfold r
        rw [← Finset.sum_sub_distrib]
        apply I.sum_mem
        intro f _
        rw [← mul_sub]
        exact I.mul_mem_left _ (hideal f)
      have hr : monomial e 1 + monomial e' 1 * tail i ∈ I := by
        rw [← hmul, ← mul_add]
        exact I.mul_mem_left _ (hrelations i)
      have htotal := I.add_mem hr hsum
      rw [← htail] at htotal
      convert htotal using 1
      ring

end PolynomialSystems
