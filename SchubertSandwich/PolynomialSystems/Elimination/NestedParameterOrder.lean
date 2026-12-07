import SchubertSandwich.PolynomialSystems.Elimination.CoefficientOrder
import Mathlib.Algebra.Polynomial.Bivariate

/-! # Successive lowest orders of two polynomial parameters -/

namespace PolynomialSystems

open MvPolynomial

variable {σ : Type*}

/-- Specialize the parameter of the coefficients, keeping the second parameter
as a polynomial variable. -/
noncomputable def specializeInnerParameter (t : ℂ)
    (p : MvPolynomial σ (Polynomial (Polynomial ℂ))) : MvPolynomial σ (Polynomial ℂ) :=
  map (Polynomial.mapRingHom (Polynomial.evalRingHom t)) p

/-- Setting the outer parameter to zero commutes with specializing the inner parameter. -/
theorem specialize_inner_outer_zero (t : ℂ)
    (p : MvPolynomial σ (Polynomial (Polynomial ℂ))) :
    specializePolynomial 0 (specializeInnerParameter t p) =
      specializePolynomial t (map (Polynomial.evalRingHom 0) p) := by
  apply MvPolynomial.ext
  intro e
  simp only [specializePolynomial, specializeInnerParameter, coeff_map]
  change ((p.coeff e).map (Polynomial.evalRingHom t)).eval 0 = ((p.coeff e).eval 0).eval t
  simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_map]
  rfl

/-- Removing the two lowest parameter orders first specializes the outer variable
at zero and then the inner one. The first order remains valid outside finitely
many specializations of the inner parameter. -/
theorem exists_nested_parameter_orders
    (p : MvPolynomial σ (Polynomial (Polynomial ℂ))) (hp : p ≠ 0)
    {D : ℕ} (hD : p.IsHomogeneous D) :
    ∃ (k j : ℕ) (q : MvPolynomial σ (Polynomial (Polynomial ℂ)))
      (r : MvPolynomial σ (Polynomial ℂ)) (bad : Set ℂ),
      p = C (Polynomial.X ^ k) * q ∧
      map (Polynomial.evalRingHom 0) q = C (Polynomial.X ^ j) * r ∧
      r.IsHomogeneous D ∧ specializePolynomial 0 r ≠ 0 ∧ bad.Finite ∧
      ∀ t ∉ bad, specializeInnerParameter t p =
          C (Polynomial.X ^ k) * specializeInnerParameter t q ∧
        specializePolynomial 0 (specializeInnerParameter t q) ≠ 0 := by
  obtain ⟨k, q, hq, hq₀, hqD⟩ := exists_parameter_order_over_ring p hp hD
  let first := map (Polynomial.evalRingHom 0) q
  obtain ⟨j, r, hr, hr₀, hrD⟩ := exists_parameter_order first hq₀
    (hqD.map (Polynomial.evalRingHom 0))
  obtain ⟨e, he⟩ := support_nonempty.mpr hq₀
  have he₀ : first.coeff e ≠ 0 := mem_support_iff.mp he
  let bad := {t : ℂ | (first.coeff e).IsRoot t}
  refine ⟨k, j, q, r, bad, hq, hr, hrD, hr₀, Polynomial.finite_setOfPred_isRoot he₀, ?_⟩
  intro t ht
  constructor
  · simp only [specializeInnerParameter, hq, map_mul, map_C, map_pow, Polynomial.coe_mapRingHom,
      Polynomial.map_X]
  · rw [specialize_inner_outer_zero]
    intro hz
    apply ht
    have h := congrArg (fun a : MvPolynomial σ ℂ => a.coeff e) hz
    rw [specializePolynomial, coeff_map, show (0 : MvPolynomial σ ℂ).coeff e = 0 by simp] at h
    exact h

end PolynomialSystems
