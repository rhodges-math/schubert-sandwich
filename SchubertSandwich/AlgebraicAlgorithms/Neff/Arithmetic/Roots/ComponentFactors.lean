
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.LineRoots

/-! # Real factors and the two coordinate polynomials -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial

private theorem componentPolynomial_eq_of_parts {q : ℂ[X]} {u v : ℝ[X]}
    (h : u.map Complex.ofRealHom + C Complex.I * v.map Complex.ofRealHom = q) (imag : Bool) :
    componentPolynomial q imag = if imag then v else u := by
  ext j
  rw [componentPolynomial_coeff, ← h, coeff_add, coeff_C_mul, coeff_map, coeff_map]
  change (if imag then (((u.coeff j : ℂ) + Complex.I * (v.coeff j : ℂ))).im
      else (((u.coeff j : ℂ) + Complex.I * (v.coeff j : ℂ))).re) = _
  cases imag <;> simp [Complex.mul_im, Complex.mul_re]

/-- Multiplication by a real factor multiplies both coordinate polynomials by that factor. -/
theorem componentPolynomial_real_mul (a : ℝ[X]) (q : ℂ[X]) (imag : Bool) :
    componentPolynomial (a.map Complex.ofRealHom * q) imag = a * componentPolynomial q imag := by
  have heq := componentPolynomial_eq_of_parts
    (u := a * componentPolynomial q false) (v := a * componentPolynomial q true)
    (q := a.map Complex.ofRealHom * q) ?_ imag
  · cases imag <;> simpa using heq
  · rw [Polynomial.map_mul, Polynomial.map_mul]
    linear_combination (a.map Complex.ofRealHom) * componentPolynomial_recombine q

/-- The real component of a monic complex polynomial retains its degree. -/
theorem monicRealComponent_natDegree {q : ℂ[X]} (hq : q.Monic) :
    (componentPolynomial q false).natDegree = q.natDegree := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [componentPolynomial_coeff, coeff_eq_zero_of_natDegree_lt hj]
    simp
  · rw [componentPolynomial_coeff, coeff_natDegree, hq.leadingCoeff]
    simp

/-- The imaginary component of a nonconstant monic complex polynomial has smaller degree. -/
theorem monicImagComponent_natDegree_lt {q : ℂ[X]} (hq : q.Monic)
    (hn : 0 < q.natDegree) :
    (componentPolynomial q true).natDegree < q.natDegree := by
  suffices (componentPolynomial q true).natDegree ≤ q.natDegree - 1 by omega
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases he : j = q.natDegree
  · rw [he, componentPolynomial_coeff, coeff_natDegree, hq.leadingCoeff]
    simp
  · have hgreater : q.natDegree < j := by omega
    rw [componentPolynomial_coeff, coeff_eq_zero_of_natDegree_lt hgreater]
    simp

end PolynomialSystems
