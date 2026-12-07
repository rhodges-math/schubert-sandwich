import SchubertSandwich.PolynomialSystems.Elimination.CoefficientParameter
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Div

/-! # The first nonzero coefficient of a parameter polynomial -/

namespace PolynomialSystems

open MvPolynomial

variable {σ : Type*}

/-- Remove the lowest common parameter power from the coefficients. The specialization
at zero of the remaining polynomial is nonzero, and its degree in the other variables
is unchanged when the family is homogeneous. -/
theorem exists_parameter_order_over_ring {K : Type*} [CommRing K]
    (p : MvPolynomial σ (Polynomial K)) (hp : p ≠ 0) {D : ℕ}
    (hD : p.IsHomogeneous D) :
    ∃ (k : ℕ) (q : MvPolynomial σ (Polynomial K)),
      p = C (Polynomial.X ^ k) * q ∧ map (Polynomial.evalRingHom 0) q ≠ 0 ∧ q.IsHomogeneous D := by
  classical
  let order := fun e => (p.coeff e).natTrailingDegree
  let orders := p.support.image order
  have horders : orders.Nonempty := (support_nonempty.mpr hp).image order
  let k := orders.min' horders
  let r := fun (e : σ →₀ ℕ) => (p.coeff e) /ₘ Polynomial.X ^ k
  let q := ∑ e ∈ p.support, monomial e (r e)
  have hcoeff (e : σ →₀ ℕ) (he : e ∈ p.support) : q.coeff e = r e := by
    rw [coeff_sum, Finset.sum_eq_single_of_mem e he]
    · simp
    · intro j _ hje
      simp [coeff_monomial, hje]
  have hcoeffOutside (e : σ →₀ ℕ) (he : e ∉ p.support) : q.coeff e = 0 := by
    rw [coeff_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hje : j ≠ e := fun h => he (h ▸ hj)
    simp [coeff_monomial, hje]
  have hfactor (e : σ →₀ ℕ) (he : e ∈ p.support) : p.coeff e = Polynomial.X ^ k * r e := by
    have hk : k ≤ order e := orders.min'_le _ (Finset.mem_image_of_mem _ he)
    have hdiv : Polynomial.X ^ k ∣ p.coeff e := Polynomial.X_pow_dvd_iff.mpr fun j hj =>
      Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hj.trans_le hk)
    have hmod := (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_pow k)).mpr hdiv
    have h := Polynomial.modByMonic_add_div (p.coeff e) (Polynomial.X ^ k)
    rw [hmod, zero_add] at h
    exact h.symm
  refine ⟨k, q, ?_, ?_, ?_⟩
  · apply MvPolynomial.ext
    intro e
    rw [coeff_C_mul]
    by_cases he : e ∈ p.support
    · rw [hcoeff e he]
      exact hfactor e he
    · rw [hcoeffOutside e he, mul_zero]
      exact notMem_support_iff.mp he
  · have hmin : k ∈ orders := orders.min'_mem horders
    obtain ⟨e, he, hk⟩ := Finset.mem_image.mp hmin
    have h : (p.coeff e).coeff k = (r e).coeff 0 :=
      (congrArg (fun g : Polynomial K => g.coeff k) (hfactor e he)).trans
        (by simpa only [zero_add] using Polynomial.coeff_X_pow_mul (r e) k 0)
    have hn : (p.coeff e).coeff k ≠ 0 := by
      rw [← hk]
      exact Polynomial.coeff_natTrailingDegree_ne_zero.mpr (mem_support_iff.mp he)
    intro hq
    have hz := congrArg (fun g : MvPolynomial σ K => g.coeff e) hq
    change (map (Polynomial.evalRingHom 0) q).coeff e = 0 at hz
    rw [coeff_map, hcoeff e he] at hz
    change (r e).eval 0 = 0 at hz
    rw [← Polynomial.coeff_zero_eq_eval_zero] at hz
    exact hn (h.trans hz)
  · intro e he
    apply hD
    exact mem_support_iff.mp (by
      by_contra! h
      exact he (hcoeffOutside _ h))

/-- The first nonzero parameter coefficient over a field is the specialization
at zero after removing the common parameter power. -/
theorem exists_parameter_order {K : Type*} [Field K]
    (p : MvPolynomial σ (Polynomial K)) (hp : p ≠ 0) {D : ℕ} (hD : p.IsHomogeneous D) :
    ∃ (k : ℕ) (q : MvPolynomial σ (Polynomial K)),
      p = C (Polynomial.X ^ k) * q ∧ specializePolynomial 0 q ≠ 0 ∧ q.IsHomogeneous D :=
  exists_parameter_order_over_ring p hp hD

end PolynomialSystems
