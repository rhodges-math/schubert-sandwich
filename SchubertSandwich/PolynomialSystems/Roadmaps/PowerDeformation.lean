import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # The leading forms of a power deformation -/

namespace PolynomialSystems

open Finset MvPolynomial

variable {σ K : Type*} [CommRing K]

/-- Every nonzero coefficient of a partial derivative comes from a
coefficient of degree one larger. -/
theorem totalDegree_pderiv_le_pred (p : MvPolynomial σ K) (j : σ) {d : ℕ}
    (hp : p.totalDegree ≤ d) : (pderiv j p).totalDegree ≤ d - 1 := by
  classical
  unfold MvPolynomial.totalDegree
  apply Finset.sup_le
  intro e he
  have hcoeff := mem_support_iff.mp he
  rw [coeff_pderiv] at hcoeff
  have hmem : e + Finsupp.single j 1 ∈ p.support :=
    mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
  have hsum : e.degree + 1 ≤ d := by
    have hedegree : (e + Finsupp.single j 1).degree ≤ d := (le_totalDegree hmem).trans hp
    simpa only [map_add, Finsupp.degree_single] using hedegree
  change e.degree ≤ d - 1
  omega

/-- Partial differentiation commutes with taking the homogeneous
component after decreasing its degree by one. -/
theorem homogeneousComponent_pderiv_pred (p : MvPolynomial σ K) (j : σ) {d : ℕ}
    (hd : 0 < d) :
    homogeneousComponent (d - 1) (pderiv j p) = pderiv j (homogeneousComponent d p) := by
  classical
  ext e
  simp only [coeff_homogeneousComponent, coeff_pderiv, map_add, Finsupp.degree_single]
  by_cases h : e.degree = d - 1
  · simp [h, Nat.sub_one_add_one_eq_of_pos hd]
  · have h' : e.degree + 1 ≠ d := by omega
    simp [h, h']

variable [Fintype σ]

/-- The homogeneous sum of weighted coordinate powers. -/
noncomputable def weightedPowerPolynomial (weight : σ → K) (d : ℕ) : MvPolynomial σ K :=
  ∑ j, C (weight j) * X j ^ d

/-- A weighted power polynomial is homogeneous of its chosen degree. -/
theorem weightedPowerPolynomial_isHomogeneous (weight : σ → K) (d : ℕ) :
    (weightedPowerPolynomial weight d).IsHomogeneous d := by
  unfold weightedPowerPolynomial
  exact IsHomogeneous.sum _ _ _ fun j _ => isHomogeneous_C_mul_X_pow (weight j) j d

/-- Evaluating the weighted power polynomial gives the sum of the weighted coordinate powers. -/
@[simp] private theorem aeval_weightedPowerPolynomial (weight : σ → K) (d : ℕ) (x : σ → K) :
    aeval x (weightedPowerPolynomial weight d) = ∑ j, weight j * x j ^ d := by
  simp [weightedPowerPolynomial]

/-- A partial derivative of a weighted power polynomial has one monomial. -/
theorem pderiv_weightedPowerPolynomial (weight : σ → K) (d : ℕ) (j : σ) :
    pderiv j (weightedPowerPolynomial weight d) = C ((d : K) * weight j) * X j ^ (d - 1) := by
  classical
  simp only [weightedPowerPolynomial, map_sum, pderiv_C_mul, pderiv_pow]
  rw [sum_eq_single j]
  · simp [map_mul, mul_comm, mul_left_comm, mul_assoc]
  · intro i _ hij
    simp [pderiv_X_of_ne hij]
  · simp

end PolynomialSystems
