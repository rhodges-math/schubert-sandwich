import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Degrees in the coefficients of parametric polynomials -/

namespace PolynomialSystems

open Finset MvPolynomial

variable {K σ ι : Type*} [CommRing K]

/-- Each coefficient, viewed as a polynomial in the parameter, has the given degree bound. -/
def HasCoefficientDegreeBound (p : MvPolynomial σ (Polynomial K)) (bound : ℕ) : Prop :=
  ∀ e, (p.coeff e).natDegree ≤ bound

namespace HasCoefficientDegreeBound

variable {p q : MvPolynomial σ (Polynomial K)} {a b : ℕ}

/-- A degree bound can be enlarged. -/
theorem mono (hp : HasCoefficientDegreeBound p a) (h : a ≤ b) :
    HasCoefficientDegreeBound p b :=
  fun e => (hp e).trans h

/-- The degree of the coefficient of a monomial is the only possible nonzero degree. -/
theorem monomial (e : σ →₀ ℕ) (c : Polynomial K) (h : c.natDegree ≤ a) :
    HasCoefficientDegreeBound (MvPolynomial.monomial e c) a := by
  classical
  intro f
  by_cases he : e = f <;> simp [coeff_monomial, he, h]

/-- A bound on the polynomial coefficient is a bound for the constant polynomial. -/
theorem C (c : Polynomial K) (h : c.natDegree ≤ a) :
    HasCoefficientDegreeBound (MvPolynomial.C c : MvPolynomial σ (Polynomial K)) a :=
  monomial 0 c h

/-- Promoting the coefficients of an old polynomial introduces no degree in the parameter. -/
theorem map_C (p : MvPolynomial σ K) :
    HasCoefficientDegreeBound (MvPolynomial.map Polynomial.C p) 0 := by
  intro e
  rw [MvPolynomial.coeff_map, Polynomial.natDegree_C]

/-- A coordinate variable has constant coefficients. -/
theorem X (i : σ) : HasCoefficientDegreeBound (MvPolynomial.X i : MvPolynomial σ (Polynomial K)) 0
  :=
  monomial _ 1 (by simp)

/-- Addition preserves the larger of the coefficient bounds. -/
theorem add (hp : HasCoefficientDegreeBound p a) (hq : HasCoefficientDegreeBound q b) :
    HasCoefficientDegreeBound (p + q) (max a b) := by
  intro e
  rw [show (p + q).coeff e = p.coeff e + q.coeff e from rfl]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le_max (hp e) (hq e))

/-- Negation preserves a coefficient degree bound. -/
theorem neg (hp : HasCoefficientDegreeBound p a) : HasCoefficientDegreeBound (-p) a := by
  intro e
  rw [MvPolynomial.coeff_neg, Polynomial.natDegree_neg]
  exact hp e

/-- Subtraction preserves the larger of the coefficient bounds. -/
theorem sub (hp : HasCoefficientDegreeBound p a) (hq : HasCoefficientDegreeBound q b) :
    HasCoefficientDegreeBound (p - q) (max a b) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

/-- Multiplication adds the coefficient degree bounds. -/
theorem mul (hp : HasCoefficientDegreeBound p a) (hq : HasCoefficientDegreeBound q b) :
    HasCoefficientDegreeBound (p * q) (a + b) := by
  classical
  intro e
  rw [coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u _
  exact Polynomial.natDegree_mul_le.trans (add_le_add (hp u.1) (hq u.2))

/-- A finite sum preserves a common coefficient degree bound. -/
theorem sum (s : Finset ι) (f : ι → MvPolynomial σ (Polynomial K))
    (hf : ∀ i ∈ s, HasCoefficientDegreeBound (f i) a) :
    HasCoefficientDegreeBound (∑ i ∈ s, f i) a := by
  intro e
  rw [coeff_sum]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => hf i hi e

/-- A finite product sums the coefficient degree bounds. -/
theorem prod (s : Finset ι) (f : ι → MvPolynomial σ (Polynomial K)) (b : ι → ℕ)
    (hf : ∀ i ∈ s, HasCoefficientDegreeBound (f i) (b i)) :
    HasCoefficientDegreeBound (∏ i ∈ s, f i) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty, map_one] using
      (C (σ := σ) (1 : Polynomial K) (a := 0) (by simp))
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (hf i (mem_insert_self _ _)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

/-- Taking a power multiplies the coefficient degree bound by the exponent. -/
theorem pow (hp : HasCoefficientDegreeBound p a) (n : ℕ) :
    HasCoefficientDegreeBound (p ^ n) (a * n) := by
  induction n with
  | zero => simpa only [pow_zero, Nat.mul_zero, map_one] using C (σ := σ) (1 : Polynomial K) (by
    simp)
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact ih.mul hp

/-- Partial differentiation in a coordinate leaves the coefficient degree bound unchanged. -/
theorem pderiv (hp : HasCoefficientDegreeBound p a) (i : σ) :
    HasCoefficientDegreeBound (MvPolynomial.pderiv i p) a := by
  intro e
  rw [coeff_pderiv, ← Nat.cast_succ]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_natCast, Nat.add_zero]
  exact hp _

end HasCoefficientDegreeBound

end PolynomialSystems
