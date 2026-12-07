import SchubertSandwich.PolynomialSystems.Elimination.SparseComplexRoots

/-! # Power polynomials with a specified coefficient vector -/

namespace PolynomialSystems

open Polynomial
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- Put the coordinates at their assigned powers of the univariate variable. -/
noncomputable def powerPolynomial (degree : ι → ℕ) (c : ι → ℂ) : ℂ[X] :=
  ∑ i, monomial (degree i) (c i)

/-- Distinct powers retain their individual vector coefficients. -/
theorem powerPolynomial_coeff (degree : ι → ℕ) (hinj : Function.Injective degree)
    (c : ι → ℂ) (j : ι) : (powerPolynomial degree c).coeff (degree j) = c j := by
  rw [powerPolynomial, finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    have he : degree j ≠ degree i := fun h => hij (hinj h.symm)
    simp [coeff_monomial, Ne.symm he]
  · simp

/-- Evaluating the polynomial gives the corresponding power sum. -/
theorem powerPolynomial_eval (degree : ι → ℕ) (c : ι → ℂ) (x : ℂ) :
    (powerPolynomial degree c).eval x = ∑ i, c i * x ^ degree i := by
  simp only [powerPolynomial, eval_finsetSum, eval_monomial]

/-- A nonzero vector at distinct powers gives a nonzero polynomial. -/
theorem powerPolynomial_ne_zero (degree : ι → ℕ) (hinj : Function.Injective degree)
    {c : ι → ℂ} (hc : c ≠ 0) : powerPolynomial degree c ≠ 0 := by
  intro h
  apply hc
  funext i
  rw [← powerPolynomial_coeff degree hinj c i, h, coeff_zero]
  rfl

/-- The polynomial support cannot exceed the number of nonzero entries in the
coefficient vector. -/
theorem card_powerPolynomial_support_le (degree : ι → ℕ) (c : ι → ℂ) :
    (powerPolynomial degree c).support.card ≤ (Finset.univ.filter fun i => c i ≠ 0).card := by
  let A := Finset.univ.filter (fun i => c i ≠ 0)
  have hsub : (powerPolynomial degree c).support ⊆ A.image degree := by
    intro j hj
    by_contra! hn
    apply (mem_support_iff.mp hj)
    rw [powerPolynomial, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    by_cases he : j = degree i
    · have hz : c i = 0 := by
        by_contra hnz
        exact hn (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnz⟩, he.symm⟩)
      simp [hz]
    · simp [coeff_monomial, Ne.symm he]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- At distinct positive arguments, every nonzero coefficient vector of a
vanishing power sum has more nonzero entries than there are arguments. -/
theorem card_lt_nonzero_of_power_equations {κ : Type*} [Fintype κ] (points : κ → ℝ)
    (hpositive : ∀ i, 0 < points i) (hpoints : Function.Injective points) (degree : ι → ℕ)
    (hdegree : Function.Injective degree) (c : ι → ℂ) (hc : c ≠ 0)
    (he : ∀ i, (∑ j, c j * (points i : ℂ) ^ degree j) = 0) :
    Fintype.card κ < (Finset.univ.filter fun j => c j ≠ 0).card := by
  let S := Finset.univ.image points
  have hS : S.card = Fintype.card κ := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ hpoints, Finset.card_univ]
  rw [← hS]
  refine (card_pos_roots_lt_complex_support (powerPolynomial degree c)
    (powerPolynomial_ne_zero degree hdegree hc) S ?_).trans_le (card_powerPolynomial_support_le _ _)
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  refine ⟨hpositive i, ?_⟩
  change (powerPolynomial degree c).eval (points i : ℂ) = 0
  rw [powerPolynomial_eval, he]

end PolynomialSystems
