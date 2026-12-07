import SchubertSandwich.PolynomialSystems.Elimination.Homogenization

/-! # Homogeneous evaluation and affine projective coordinates -/

namespace PolynomialSystems

open MvPolynomial

variable {σ R : Type*} [CommSemiring R]

/-- Scaling all coordinates of an exactly homogeneous polynomial multiplies its value by
the same scalar raised to its degree. -/
theorem aeval_homogeneous_scale {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : R) (x : σ → R) : aeval (fun i => c * x i) p = c ^ d * aeval x p := by
  classical
  calc
    aeval (fun i => c * x i) p =
        ∑ e ∈ p.support, aeval (fun i => c * x i) (monomial e (p.coeff e)) := by
      conv_lhs => rw [p.as_sum, map_sum]
    _ = ∑ e ∈ p.support, c ^ d * aeval x (monomial e (p.coeff e)) := by
      apply Finset.sum_congr rfl
      intro e he
      have hpow : (e.prod fun _ k => c ^ k) = c ^ d := by
        rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← hp.degree_eq_sum_deg_support he]
      simp only [aeval_monomial, Algebra.algebraMap_self_apply, mul_pow, Finsupp.prod_mul, hpow]
      ac_rfl
    _ = _ := by rw [← Finset.mul_sum, ← map_sum, ← p.as_sum]

variable {K : Type*} [Field K]

/-- A projective vector with a nonzero denominator is a scalar multiple of its standard
affine lift. -/
theorem projectiveLift_affine_eq (v : Option σ → K) (hv : v none ≠ 0) :
    v = fun i => v none * projectiveLift 1 (fun j => v (some j) / v none) i := by
  funext i
  cases i with
  | none => simp
  | some j =>
    change v (some j) = v none * (v (some j) / v none)
    rw [mul_comm, div_mul_cancel₀ _ hv]

variable [Fintype σ]

/-- Evaluate the homogenization in any nonzero chart denominator. -/
theorem aeval_homogenizeAt_divide (p : MvPolynomial σ K) {d : ℕ} (hp : p.totalDegree ≤ d)
    (v : Option σ → K) (hv : v none ≠ 0) :
    aeval v (homogenizeAt d p) = v none ^ d * aeval (fun i => v (some i) / v none) p := by
  conv_lhs => rw [projectiveLift_affine_eq v hv]
  rw [aeval_homogeneous_scale (homogenizeAt_isHomogeneous _ _), aeval_homogenizeAt_affine _ hp]

/-- A zero at a nonzero denominator is equivalent to a zero of its affine image. -/
theorem aeval_homogenizeAt_eq_zero_iff (p : MvPolynomial σ K) {d : ℕ} (hp : p.totalDegree ≤ d)
    (v : Option σ → K) (hv : v none ≠ 0) :
    aeval v (homogenizeAt d p) = 0 ↔ aeval (fun i => v (some i) / v none) p = 0 := by
  rw [aeval_homogenizeAt_divide p hp v hv, mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hv)

end PolynomialSystems
