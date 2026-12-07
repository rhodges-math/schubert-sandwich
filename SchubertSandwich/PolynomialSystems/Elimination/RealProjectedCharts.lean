import SchubertSandwich.PolynomialSystems.Elimination.ProjectedChartTests

/-! # Real chart witnesses for affine factors of a resultant -/

namespace PolynomialSystems

open MvPolynomial

variable {n D : ℕ}

private theorem eval_map_real_complex (p : Polynomial ℝ) (t : ℝ) :
    (p.map Complex.ofRealHom).eval (t : ℂ) = ((p.eval t : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]
  change p.eval₂ Complex.ofRealHom (Complex.ofRealHom t) = Complex.ofRealHom (p.eval t)
  exact Polynomial.eval₂_hom (p := p) Complex.ofRealHom t

private theorem map_momentProjection (R : MvPolynomial (Option (Fin n)) ℝ) (a : ℕ) :
    (projectToUnivariate (momentDirection a) R).map Complex.ofRealHom =
      projectToUnivariate (momentDirection a) (map Complex.ofRealHom R) := by
  have h : Complex.ofRealHom ∘ momentDirection (K := ℝ) (n := n) a = momentDirection (K := ℂ) a :=
    by
    funext j
    simp only [Function.comp_apply, momentDirection, Complex.ofRealHom_eq_coe, Complex.ofReal_pow,
      Complex.ofReal_natCast]
  rw [map_projectToUnivariate, h]

/-- A real affine factor is represented by a real root in one of the bounded
moment-curve projections and one of its Taylor charts. -/
theorem exists_real_projectedChart (R : MvPolynomial (Option (Fin n)) ℝ)
    (v : Fin D → Option (Fin n) → ℂ) (hv : ∀ i, v i ≠ 0) (c : ℂ) (hc : c ≠ 0)
    (hR : map Complex.ofRealHom R = C c * ∏ i, projectiveLinear (v i))
    (i : Fin D) (hi : v i none ≠ 0) (x : Fin n → ℝ)
    (hx : ∀ j, (x j : ℂ) = affineCoordinates (v i) j) :
    ∃ (a : ℕ) (m : ℕ) (t : ℝ), a ≤ n * D ^ 2 ∧ m < D ∧
      (projectToUnivariate (momentDirection a) R).IsRoot t ∧
      (projectedChart R a m none).eval t ≠ 0 ∧
      ∀ j, (projectedChart R a m (some j)).eval t / (projectedChart R a m none).eval t = x j := by
  obtain ⟨a, ha, _, H⟩ := exists_projected_product_recovery v hv c hc
  obtain ⟨z, hz, hzEq, m, hm, _, hDen, hValue⟩ := H i hi
  let t := -(∑ j : Fin n, x j * momentDirection a j)
  have hzReal : z = (t : ℂ) := by
    rw [hzEq]
    simp only [t, Complex.ofReal_neg, Complex.ofReal_sum, Complex.ofReal_mul, hx, momentDirection,
      Complex.ofReal_pow, Complex.ofReal_natCast]
  let Z := map Complex.ofRealHom R
  have hZ : Z = C c * ∏ i, projectiveLinear (v i) := hR
  have hproj : (projectToUnivariate (momentDirection a) R).IsRoot t := by
    apply Complex.ofReal_injective
    change (((projectToUnivariate (momentDirection a) R).eval t : ℝ) : ℂ) = 0
    rw [← eval_map_real_complex, map_momentProjection, ← hzReal, hR]
    exact hz
  have hLift (j : Option (Fin n)) : (((projectedChart R a m j).eval t : ℝ) : ℂ) =
      (projectedChart Z a m j).eval z := by
    rw [← eval_map_real_complex, map_projectedChart, ← hzReal]
  have hCden : (projectedChart Z a m none).eval z ≠ 0 := by
    rw [projectedChart, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.taylor_coeff, hZ]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) hDen
  refine ⟨a, m, t, ha, hm, hproj, fun h => hCden (by rw [← hLift, h, Complex.ofReal_zero]),
    fun j => ?_⟩
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_div, hLift, hx]
  simp only [projectedChart, Polynomial.eval_mul, Polynomial.eval_C, ← Polynomial.taylor_coeff, hZ]
  exact hValue j

end PolynomialSystems
