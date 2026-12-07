import SchubertSandwich.PolynomialSystems.Elimination.RealCriticalLimits
import SchubertSandwich.PolynomialSystems.Elimination.ScaledDiagonalResultant
import SchubertSandwich.PolynomialSystems.Elimination.JacobianHomogeneous

/-! # A resultant encoding of every real isolated zero of a nonnegative polynomial -/

namespace PolynomialSystems

open MvPolynomial

variable {n D : ℕ}

/-- The negative even-power perturbation used to sample isolated real zeros. -/
noncomputable def negativePurePowers {K : Type*} [CommRing K] (D : ℕ) : MvPolynomial (Fin n) K :=
  -∑ i, X i ^ D

/-- The pure-power perturbation is independent of the coefficient field. -/
theorem map_negativePurePowers {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (D : ℕ) :
    map f (negativePurePowers (K := K) (n := n) D) = negativePurePowers D := by
  simp only [negativePurePowers, map_neg, map_sum, map_pow, map_X]

/-- The pure-power perturbation has at most its declared degree. -/
theorem negativePurePowers_degree (D : ℕ) :
    (negativePurePowers D : MvPolynomial (Fin n) ℝ).totalDegree ≤ D := by
  rw [negativePurePowers, totalDegree_neg]
  apply totalDegree_finsetSum_le
  intro j _
  exact (isHomogeneous_X_pow j D).totalDegree_le

/-- Even powers make the negative perturbation everywhere nonpositive. -/
theorem negativePurePowers_nonpos (hD : Even D) (x : Fin n → ℝ) :
    aeval x (negativePurePowers (K := ℝ) D) ≤ 0 := by
  rw [negativePurePowers, map_neg, map_sum]
  simp only [map_pow, aeval_X, neg_nonpos]
  exact Finset.sum_nonneg (fun j _ => hD.pow_nonneg (x j))

/-- The derivative is a single scaled power of its own variable. -/
theorem pderiv_negativePurePowers (D : ℕ) (i : Fin n) :
    pderiv i (negativePurePowers D) = C (-(D : ℝ)) * X i ^ (D - 1) := by
  classical
  rw [negativePurePowers, map_neg, map_sum, Finset.sum_eq_single i]
  · rw [pderiv_pow, pderiv_X_self, mul_one, map_neg, map_natCast, neg_mul]
  · intro j _ hij
    rw [pderiv_pow, pderiv_X_of_ne hij, mul_zero]
  · simp

private theorem specialize_gradient_degree_le (p q : MvPolynomial (Fin n) ℝ)
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) (t : ℂ) (j : Fin n) :
    (specializePolynomial t (realGradientLine p q j)).totalDegree ≤ D - 1 := by
  have hm (r : MvPolynomial (Fin n) ℝ) : (map Complex.ofRealHom r).totalDegree ≤ r.totalDegree :=
    Finset.sup_mono (support_map_subset _ _)
  have h := specializePolynomial_line_degree_le ((hm p).trans hp) ((hm q).trans hq) t
  change (map (Polynomial.evalRingHom t) (pderiv j (polynomialLine
    (map Complex.ofRealHom p) (map Complex.ofRealHom q)))).totalDegree ≤ D - 1
  rw [← pderiv_map]
  exact (pderiv_totalDegree_lt _ _).trans (Nat.sub_le_sub_right h 1)

end PolynomialSystems
