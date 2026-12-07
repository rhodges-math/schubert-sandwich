import SchubertSandwich.PolynomialSystems.BoundedSupport
import SchubertSandwich.PolynomialSystems.Evaluation
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # Counting common zeros from monic power relations -/
namespace PolynomialSystems

open Finset MvPolynomial

variable {σ K : Type*} [Field K] [Fintype σ]

private theorem boundedSupport_project_surjective (I : Ideal (MvPolynomial σ K))
    {D : ℕ} (tail : σ → MvPolynomial σ K)
    (hdegree : ∀ i, (tail i).totalDegree < D)
    (hrelations : ∀ i, X i ^ D + tail i ∈ I) :
    Function.Surjective ((Ideal.Quotient.mkₐ K I).toLinearMap.domRestrict
      (MvPolynomial.restrictSupport K {exponent : σ →₀ ℕ | ∀ i, exponent i < D})) := by
  classical
  let proj := Ideal.Quotient.mkₐ K I
  let bounded := MvPolynomial.restrictSupport K {exponent : σ →₀ ℕ | ∀ i, exponent i < D}
  let stage := bounded.map proj.toLinearMap
  have hmonomial (n : ℕ) : ∀ e : σ →₀ ℕ, e.degree = n → ∀ a : K,
      proj (monomial e a) ∈ stage := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro e he a
      by_cases hsmall : ∀ i, e i < D
      · refine ⟨monomial e a, ?_, rfl⟩
        apply (MvPolynomial.mem_restrictSupport_iff K).mpr
        intro d hd
        have hs : (monomial e a).support ⊆ {e} := support_monomial_subset
        have hde : d = e := Finset.mem_singleton.mp (hs hd)
        subst d
        exact hsmall
      push Not at hsmall
      obtain ⟨i, hi⟩ := hsmall
      let e' := e - Finsupp.single i D
      have hsplit : e' + Finsupp.single i D = e :=
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
      have hdeg_split : e'.degree + D = e.degree := by
        simpa only [map_add, Finsupp.degree_single] using congrArg Finsupp.degree hsplit
      have hfactor : monomial e' a * X i ^ D = monomial e a := by
        rw [X_pow_eq_monomial, monomial_mul_monomial, hsplit, mul_one]
      let rem := monomial e' a * tail i
      have hrem : rem.totalDegree < n := by
        refine (totalDegree_mul _ _).trans_lt ?_
        have ha : (monomial e' a).totalDegree ≤ e'.degree := totalDegree_monomial_le e' a
        have hb := hdegree i
        omega
      have heq : proj (monomial e a) = -proj rem := by
        have hz : proj (monomial e' a * (X i ^ D + tail i)) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (I.mul_mem_left _ (hrelations i))
        rw [mul_add, hfactor, map_add] at hz
        exact eq_neg_iff_add_eq_zero.mpr hz
      rw [heq]
      apply stage.neg_mem
      rw [rem.as_sum, map_sum]
      exact stage.sum_mem fun e he => ih e.degree ((le_totalDegree he).trans_lt hrem) e rfl _
  intro x
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hp : proj p ∈ stage := by
    rw [p.as_sum, map_sum]
    exact stage.sum_mem fun e _ => hmonomial e.degree e rfl _
  obtain ⟨q, hq, heq⟩ := hp
  exact ⟨⟨q, hq⟩, heq⟩

/-- Monic coordinate relations of degree D with lower-degree tails
give at most D to the kth power distinct common zeros in k variables. -/
theorem finite_zeroLocus_card_of_powerRelations (I : Ideal (MvPolynomial σ K))
    {D : ℕ} (tail : σ → MvPolynomial σ K)
    (hdegree : ∀ i, (tail i).totalDegree < D)
    (hrelations : ∀ i, X i ^ D + tail i ∈ I) :
    (zeroLocus K I).Finite ∧ (zeroLocus K I).ncard ≤ D ^ Fintype.card σ := by
  classical
  have hsurj := boundedSupport_project_surjective I tail hdegree hrelations
  have := finite_bounded_support (R := K) (σ := σ) (fun _ => D)
  have := Module.Finite.of_surjective _ hsurj
  refine ⟨finite_zeroLocus I, (card_zeroLocus_le_finrank I).trans ?_⟩
  apply (LinearMap.finrank_le_finrank_of_surjective hsurj).trans_eq
  simpa only [Finset.prod_const, Finset.card_univ] using
    finrank_bounded_support (K := K) (σ := σ) (fun _ => D)

end PolynomialSystems
