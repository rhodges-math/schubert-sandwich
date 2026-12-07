import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.DivisionBounds
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! # Exact dyadic rounding for rational polynomial coefficients -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

/-- Floor rounding to a rational with the common denominator 2^precision. -/
def rationalDyadicFloor (precision : ℕ) (value : ℚ) : ℚ :=
  ((⌊value * (2 : ℚ) ^ precision⌋ : ℤ) : ℚ) / (2 : ℚ) ^ precision

/-- The rounding error is at most one grid cell. -/
theorem rationalDyadicFloor_error (precision : ℕ) (value : ℚ) :
    |(rationalDyadicFloor precision value : ℝ) - (value : ℝ)| ≤ (1 / 2 : ℝ) ^ precision := by
  let M := (2 : ℝ) ^ precision
  have hM : 0 < M := by dsimp [M]; positivity
  have hr :
      (rationalDyadicFloor precision value : ℝ) = ((⌊(value : ℝ) * M⌋ : ℤ) : ℝ) / M := by
    unfold rationalDyadicFloor
    have h : (↑(value * (2 : ℚ) ^ precision) : ℝ) = (value : ℝ) * M := by
      dsimp [M]
      push_cast
      rfl
    rw [← h, Rat.floor_cast]
    push_cast [M]
    rfl
  have h0 := Int.floor_le ((value : ℝ) * M)
  have h1 := Int.lt_floor_add_one ((value : ℝ) * M)
  have hlow : (value : ℝ) - 1 / M ≤ (rationalDyadicFloor precision value : ℝ) := by
    rw [hr]
    apply (le_div_iff₀ hM).mpr
    have he : ((value : ℝ) - 1 / M) * M = (value : ℝ) * M - 1 := by field_simp [hM.ne']
    rw [he]
    linarith
  have hup : (rationalDyadicFloor precision value : ℝ) ≤ value := by
    rw [hr]
    exact (div_le_iff₀ hM).mpr h0
  have h : (1 / 2 : ℝ) ^ precision = 1 / M := by rw [div_pow, one_pow]
  rw [h, abs_le]
  constructor <;> linarith

/-- Dyadic floor rounding preserves zero at every precision. -/
@[simp] theorem rationalDyadicFloor_zero (precision : ℕ) :
    rationalDyadicFloor precision 0 = 0 := by simp [rationalDyadicFloor]

/-- Dyadic floor rounding preserves one at every precision. -/
@[simp] theorem rationalDyadicFloor_one (precision : ℕ) :
    rationalDyadicFloor precision 1 = 1 := by
  unfold rationalDyadicFloor
  have h : (↑((2 : ℤ) ^ precision) : ℚ) = (2 : ℚ) ^ precision := by push_cast; rfl
  rw [one_mul, ← h, Int.floor_intCast, div_self (by positivity)]

/-- Round all coefficients with a common dyadic denominator. -/
noncomputable def roundPolynomialDyadic (p : ℚ[X]) (precision : ℕ) : ℚ[X] :=
  ∑ i ∈ range (p.natDegree + 1), monomial i (rationalDyadicFloor precision (p.coeff i))

/-- The rounded polynomial takes a dyadic floor separately on each rational coefficient. -/
@[simp] theorem roundPolynomialDyadic_coeff (p : ℚ[X]) (precision i : ℕ) :
    (roundPolynomialDyadic p precision).coeff i = rationalDyadicFloor precision (p.coeff i) := by
  unfold roundPolynomialDyadic
  rw [finsetSum_coeff]
  by_cases h : i ≤ p.natDegree
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      exact coeff_monomial_of_ne _ hk.symm
    · simp [mem_range, Nat.lt_succ_of_le h]
  · rw [coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h), rationalDyadicFloor_zero]
    apply Finset.sum_eq_zero
    intro k hk
    exact coeff_monomial_of_ne _ (by have hh := mem_range.mp hk; omega)

/-- The monic factor and its degree remain exact after coefficient rounding. -/
theorem roundPolynomialDyadic_monic_degree {p : ℚ[X]} (hp : p.Monic) (precision : ℕ) :
    (roundPolynomialDyadic p precision).Monic ∧
      (roundPolynomialDyadic p precision).natDegree = p.natDegree := by
  have ht : (roundPolynomialDyadic p precision).coeff p.natDegree = 1 := by
    simp [hp.coeff_natDegree]
  have hd : (roundPolynomialDyadic p precision).natDegree = p.natDegree := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ (by rw [ht]; exact one_ne_zero)
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [roundPolynomialDyadic_coeff, coeff_eq_zero_of_natDegree_lt hj, rationalDyadicFloor_zero]
  exact ⟨by rw [Monic, leadingCoeff, hd, ht], hd⟩

end PolynomialSystems
