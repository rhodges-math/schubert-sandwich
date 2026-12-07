import SchubertSandwich.PolynomialSystems.Elimination.IsolatedZeroPerturbation
import SchubertSandwich.PolynomialSystems.Elimination.LeadingResultantRoots

/-! # Isolated real zeros occur as limits of perturbed gradient roots -/

namespace PolynomialSystems

open MvPolynomial Filter Set Topology

variable {n : ℕ}

/-- The gradient of the interpolation between two real polynomials, represented
over the complex parameter ring. -/
noncomputable def realGradientLine (p q : MvPolynomial (Fin n) ℝ) (j : Fin n) :
    MvPolynomial (Fin n) (Polynomial ℂ) :=
  pderiv j (polynomialLine (map Complex.ofRealHom p) (map Complex.ofRealHom q))

/-- A real specialization of the gradient line is the cast of the real gradient. -/
theorem specialize_realGradientLine (p q : MvPolynomial (Fin n) ℝ)
    (e : ℝ) (j : Fin n) : specializePolynomial (e : ℂ) (realGradientLine p q j) =
      map Complex.ofRealHom (pderiv j (specializePolynomial e (polynomialLine p q))) := by
  have hline : specializePolynomial (e : ℂ) (polynomialLine
      (map Complex.ofRealHom p) (map Complex.ofRealHom q)) =
      map Complex.ofRealHom (specializePolynomial e (polynomialLine p q)) := by
    simp only [specializePolynomial_line, map_add, map_mul, map_C, map_sub,
      Complex.ofRealHom_eq_coe]
  change map (Polynomial.evalRingHom (e : ℂ)) (pderiv j (polynomialLine
    (map Complex.ofRealHom p) (map Complex.ofRealHom q))) = _
  rw [← pderiv_map]
  change pderiv j (specializePolynomial (e : ℂ) (polynomialLine
    (map Complex.ofRealHom p) (map Complex.ofRealHom q))) = _
  rw [hline, pderiv_map]

/-- Evaluation commutes with the embedding of real coefficients and coordinates into complex ones.
  -/
theorem aeval_real_to_complex (p : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    aeval (fun j => (x j : ℂ)) (map Complex.ofRealHom p) = (aeval x p : ℂ) := by
  change MvPolynomial.eval (fun j => (x j : ℂ)) (map Complex.ofRealHom p) =
    Complex.ofRealHom (MvPolynomial.eval x p)
  rw [← eval₂_eq_eval_map]
  rw [← eval₂_id]
  exact (hom_eval₂ p (RingHom.id ℝ) Complex.ofRealHom x).symm

/-- Every isolated zero of a nonnegative real polynomial is an affine limit of
gradient roots when the perturbing polynomial is nonpositive at that zero. -/
theorem affineParameterLimit_realGradientLine (p q : MvPolynomial (Fin n) ℝ) {x : Fin n → ℝ}
    (hp : ∀ y : Fin n → ℝ, 0 ≤ aeval y p) (hx : aeval x p = 0) (hq : aeval x q ≤ 0)
    (hfinite : {y : Fin n → ℝ | aeval y p = 0}.Finite) :
    AffineParameterLimit (realGradientLine p q) (fun j => (x j : ℂ)) := by
  let f := fun y : Fin n → ℝ => aeval y p
  let g := fun y : Fin n → ℝ => aeval y q
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun y => (aeval_hasStrictFDerivAt p
    y).continuousAt
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun y => (aeval_hasStrictFDerivAt q
    y).continuousAt
  let r := fun k : ℕ => (1 : ℝ) / (k + 1)
  have hr (k : ℕ) : 0 < r k := by dsimp only [r]; positivity
  have hrlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose δ hδ hmin using fun k : ℕ =>
    exists_localMin_near_isolated_zero hf hg hp hx hq hfinite (hr k)
  let e := fun k => min (δ k / 2) (r k)
  have he (k : ℕ) : e k ∈ Ioo 0 (δ k) :=
    ⟨lt_min (half_pos (hδ k)) (hr k), (min_le_left _ _).trans_lt (half_lt_self (hδ k))⟩
  have helim : Tendsto e atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds hrlim (fun k => (he k).1.le) (fun k => min_le_right _ _)
  choose y hy hm using fun k => hmin k (e k) (he k)
  have hylim : Tendsto y atTop (𝓝 x) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrlim
      (fun _ => dist_nonneg) (fun k => (Metric.mem_ball.mp (hy k)).le)
  let z := fun k j => (y k j : ℂ)
  have hzl : Tendsto z atTop (𝓝 (fun j => (x j : ℂ))) := by
    apply tendsto_pi_nhds.mpr
    intro j
    exact (Complex.continuous_ofReal.tendsto (x j)).comp (((continuous_apply j).tendsto x).comp
      hylim)
  refine ⟨e, z, fun k => (he k).1, helim, hzl, fun k i => ?_⟩
  let s := specializePolynomial (e k) (polynomialLine p q)
  have hs : (fun w : Fin n → ℝ => aeval w s) = fun w => (1 - e k) * f w + e k * g w := by
    funext w
    simp only [s, specializePolynomial_line, map_add, map_mul, map_sub, aeval_C,
      Algebra.algebraMap_self_apply]
    dsimp only [f, g]
    ring
  have hloc : IsLocalMin (fun w : Fin n → ℝ => aeval w s) (y k) := hs.symm ▸ hm k
  change aeval (fun j => (y k j : ℂ)) (specializePolynomial (e k : ℂ) (realGradientLine p q i)) = 0
  rw [specialize_realGradientLine, aeval_real_to_complex, aeval_pderiv_eq_zero_of_localMin _ _ hloc,
    Complex.ofReal_zero]

end PolynomialSystems
