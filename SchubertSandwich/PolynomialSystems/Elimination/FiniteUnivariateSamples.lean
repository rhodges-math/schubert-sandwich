import SchubertSandwich.PolynomialSystems.Elimination.UnivariateSampling
import Mathlib.Algebra.Polynomial.BigOperators

/-! # At most twice the total degree plus two univariate sign samples -/

namespace PolynomialSystems

open Polynomial

variable {ι : Type*} [Fintype ι]

/-- Ignore identically zero polynomials in the product for sign sampling. -/
noncomputable def nonzeroSampleProduct (p : ι → Polynomial ℝ) : Polynomial ℝ :=
  open Classical in ∏ i, if p i = 0 then 1 else p i

/-- Omitting zero factors makes the product of sample polynomials nonzero. -/
theorem nonzeroSampleProduct_ne_zero (p : ι → Polynomial ℝ) : nonzeroSampleProduct p ≠ 0 := by
  classical
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  by_cases hi : p i = 0 <;> simp [hi]

private theorem nonzeroSampleProduct_degree_le (p : ι → Polynomial ℝ) {D : ℕ}
    (hD : ∀ i, (p i).natDegree ≤ D) : (nonzeroSampleProduct p).natDegree ≤ Fintype.card ι * D := by
  classical
  apply (natDegree_prod_le _ _).trans
  calc
    _ ≤ ∑ _i : ι, D := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hi : p i = 0
      · simp [hi]
      · simp [hi, hD i]
    _ = _ := by simp

private theorem signSamplingPolynomial_degree_le (p : Polynomial ℝ) :
    (signSamplingPolynomial p).natDegree ≤ 2 * p.natDegree + 2 := by
  unfold signSamplingPolynomial
  have h₁ := natDegree_derivative_le p
  have h₂ : (X - C (cauchyRootBound p)).natDegree = 1 := natDegree_X_sub_C _
  have h₃ : (X + C (cauchyRootBound p)).natDegree = 1 := natDegree_X_add_C _
  exact natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add le_rfl h₁)) h₂.le)) h₃.le) |>.trans (by omega)

/-- The nonconstant case uses the roots of the product/derivative sample.
The constant case has only one sign vector. -/
noncomputable def univariateSignSamples (p : ι → Polynomial ℝ) : Finset ℝ :=
  open Classical in
  if (nonzeroSampleProduct p).natDegree = 0 then {0}
  else (signSamplingPolynomial (nonzeroSampleProduct p)).roots.toFinset

/-- Every sign vector is attained at one of the specified samples. -/
theorem exists_univariateSignSample (p : ι → Polynomial ℝ) (x : ℝ) :
    ∃ y ∈ univariateSignSamples p, ∀ i, SignType.sign ((p i).eval y) = SignType.sign ((p i).eval
      x) := by
  classical
  let f := nonzeroSampleProduct p
  let g i := if p i = 0 then 1 else p i
  have hf : f ≠ 0 := nonzeroSampleProduct_ne_zero p
  have hg (i : ι) : g i ∣ f := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  by_cases h : f.natDegree = 0
  · refine ⟨0, ?_, fun i => ?_⟩
    · change (0 : ℝ) ∈ if f.natDegree = 0 then {0} else (signSamplingPolynomial f).roots.toFinset
      simp [h]
    by_cases hpi : p i = 0
    · simp only [hpi, eval_zero]
    · have hi : (p i).natDegree ≤ f.natDegree :=
        natDegree_le_of_dvd (by simpa only [g, ite_eq_right hpi] using hg i) hf
      have he := eq_C_of_natDegree_le_zero (h ▸ hi)
      rw [he, eval_C, eval_C]
  · obtain ⟨y, hy, hySign⟩ := exists_sign_sample_of_dvd f hf g hg x
    refine ⟨y, ?_, fun i => ?_⟩
    · unfold univariateSignSamples
      change y ∈ if f.natDegree = 0 then {0} else (signSamplingPolynomial f).roots.toFinset
      rw [ite_eq_right h, Multiset.mem_toFinset, mem_roots (signSamplingPolynomial_ne_zero
        (Nat.pos_of_ne_zero h))]
      exact hy
    · by_cases hi : p i = 0
      · simp only [hi, eval_zero]
      · simpa only [g, ite_eq_right hi] using hySign i

/-- The sample count is linear in the degree of the product. -/
theorem univariateSignSamples_card_le (p : ι → Polynomial ℝ) {D : ℕ}
    (hD : ∀ i, (p i).natDegree ≤ D) : (univariateSignSamples p).card ≤ 2 * (Fintype.card ι * D) +
      2 := by
  classical
  unfold univariateSignSamples
  split
  · simp only [Finset.card_singleton]
    omega
  · exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      ((signSamplingPolynomial_degree_le _).trans (Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (nonzeroSampleProduct_degree_le p hD)) _)))

end PolynomialSystems
