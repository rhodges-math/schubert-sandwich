import SchubertSandwich.PolynomialSystems.Elimination.NestedResultantRoots
import SchubertSandwich.PolynomialSystems.Elimination.NestedGradientLine
import SchubertSandwich.PolynomialSystems.Elimination.DeformedStationarityLine
import SchubertSandwich.PolynomialSystems.Elimination.RealStationarityPencil

/-! # A family of encoded samples for each active constraint set -/

namespace PolynomialSystems

open MvPolynomial Set Filter Topology

variable {ι : Type*} {n : ℕ}

/-- Two orders and two normalized polynomials record the successive lowest
coefficients of a nested resultant. The final factor rows index its samples. -/
structure NestedResultantSamples
    (F : Fin n → MvPolynomial (Fin n) (Polynomial (Polynomial ℂ))) (degree : ℕ) where
  /-- The order of the first resultant specialization. -/
  orderFirst : ℕ
  /-- The order of the second resultant specialization. -/
  orderSecond : ℕ
  /-- The first normalized resultant. -/
  first : MvPolynomial (Option (Fin n)) (Polynomial (Polynomial ℂ))
  /-- The second normalized resultant. -/
  second : MvPolynomial (Option (Fin n)) (Polynomial ℂ)
  /-- The projective coefficients of the linear factors. -/
  rows : Fin (degree ^ n) → Option (Fin n) → ℂ
  /-- The nonzero scalar multiplying the product of linear factors. -/
  scalar : ℂ
  first_eq : symbolicResultant F degree = C (Polynomial.X ^ orderFirst) * first
  second_eq : map (Polynomial.evalRingHom 0) first = C (Polynomial.X ^ orderSecond) * second
  scalar_ne : scalar ≠ 0
  norm_rows : ∀ i, ‖rows i‖ = 1
  factor_eq : specializePolynomial 0 second = C scalar * ∏ i, projectiveLinear (rows i)

/-- For a fixed active set, the normalized nested resultant encodes every limit
of real stationarity zeros along parameters avoiding finitely many exceptions. -/
theorem exists_stationarity_sample_family (hn : 0 < n) {d D₀ : ℕ}
    (hd : 1 < d) (hD₀ : 1 < D₀) (hEven : Even D₀)
    (g : ι → MvPolynomial (Fin n) ℝ) (D : Finset ι) (hg : ∀ i ∈ D, (g i).totalDegree ≤ d)
    (a : Option ι → ℝ) (ha : ∀ i, 0 < a i) (haInj : Function.Injective a)
    (hBound : 2 * d * (1 + D.card) ≤ D₀) :
    let f := diagonalMomentConstraint d (a none)
    let P := deformedStationarityLine f g (a ∘ some) d D
    let F := nestedGradientLine P (negativePurePowers D₀)
    ∃ (samples : NestedResultantSamples F (D₀ - 1)) (bad : Set ℂ), bad.Finite ∧
      ∀ (t : ℕ → ℝ) (x : Fin n → ℝ) (y : ℕ → Fin n → ℝ),
        (∀ k, 0 < t k ∧ (t k : ℂ) ∉ bad) →
        Tendsto t atTop (𝓝 0) → Tendsto y atTop (𝓝 x) →
        (∀ k, aeval (y k) (specializePolynomial (t k) P) = 0) →
        ∃ i, samples.rows i none ≠ 0 ∧
          ∀ j, (x j : ℂ) = samples.rows i (some j) / samples.rows i none := by
  let f : MvPolynomial (Fin n) ℝ := diagonalMomentConstraint d (a none)
  let P := deformedStationarityLine f g (a ∘ some) d D
  let q : MvPolynomial (Fin n) ℝ := negativePurePowers D₀
  let F := nestedGradientLine P q
  have hP (t : ℂ) : (specializePolynomial t
      (map (Polynomial.mapRingHom Complex.ofRealHom) P)).totalDegree ≤ D₀ :=
    (stationarityLine_complex_degree_le f g (a ∘ some) d D t
      (diagonalMomentConstraint_degree_le _ _) hg).trans hBound
  have hF : ∀ t s i,
      (specializePolynomial s (specializeInnerParameter t (F i))).totalDegree ≤ D₀ - 1 :=
    nestedGradientLine_degree_le P q hP (negativePurePowers_degree D₀)
  have hr : symbolicResultant F (D₀ - 1) ≠ 0 := symbolicResultant_gradientLine_ne_zero P hD₀
  obtain ⟨k, j, p, r, bad₁, v, c, hbad₁, hp, hr', hc, hv, hProd, hLimit⟩ :=
    exists_nested_resultant_roots F (Nat.sub_pos_of_lt hD₀) hF hr
  obtain ⟨bad₂, hbad₂, hFinite⟩ := exists_finite_deformedStationarity_zeros hn hd g D hg a ha haInj
  let samples : NestedResultantSamples F (D₀ - 1) := ⟨k, j, p, r, v, c, hp, hr', hc, hv, hProd⟩
  refine ⟨samples, bad₁ ∪ bad₂, hbad₁.union hbad₂, fun t x y ht htl hyl hy => ?_⟩
  let t' := fun k => (t k : ℂ)
  let y' := fun k j => (y k j : ℂ)
  let x' := fun j => (x j : ℂ)
  have ht' (k : ℕ) : t' k ∉ bad₁ ∧ t' k ≠ 0 :=
    ⟨fun h => (ht k).2 (Or.inl h), by
      change (t k : ℂ) ≠ 0
      exact_mod_cast (ht k).1.ne'⟩
  have htl' : Tendsto t' atTop (𝓝 0) := by
    simpa only [Complex.ofReal_zero, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto 0).comp htl
  have hyl' : Tendsto y' atTop (𝓝 x') :=
    tendsto_pi_nhds.mpr fun i =>
      (Complex.continuous_ofReal.tendsto (x i)).comp (((continuous_apply i).tendsto x).comp hyl)
  apply hLimit t' x' y' ht' htl' hyl'
  intro m
  have hroot : (fun i => specializeInnerParameter (t' m) (F i)) =
      realGradientLine (specializePolynomial (t m) P) q := by
    funext i
    exact specializeInnerParam_gradientLine P q (t m) i
  rw [hroot]
  have hp0 (x : Fin n → ℝ) : 0 ≤ aeval x (specializePolynomial (t m) P) := by
    rw [specializePoly_stationarityLine]
    exact stationarityPolynomial_nonneg _ _ _ x
  exact affineParameterLimit_realGradientLine _ q hp0 (hy m) (negativePurePowers_nonpos hEven _)
    (hFinite (t m) (fun h => (ht m).2 (Or.inr h)))

end PolynomialSystems
