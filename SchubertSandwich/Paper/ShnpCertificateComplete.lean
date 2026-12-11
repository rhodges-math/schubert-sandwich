import SchubertSandwich.Paper.ShnpCertificateSound

/-! # Certified grid points for the strong-hardness selection: completeness

A point witnessing that `t` is within `τ / 4` of the exceptional set at tolerance `τ / 4` is
rounded down to the grid of mesh `2⁻q` in the lifted source cube. Radial endpoints stay fixed.
The global derivative bounds control the change in the value and in the Jacobian, and together
with the evaluation error each change is at most `τ / 4`. The rounded point therefore passes the
certificate test (`Sandwich.shnpPasses_complete`), as in the completeness paragraph of the proof
of Proposition A.1.

The bounds are the maximum-norm bounds of `Sandwich.analytic_bounds_global`, and Euclidean norms
are compared with maximum norms at a cost of `√d ≤ d`; see `Sandwich.ShnpCertificateSound` for
the resulting choice of the grid exponent.
-/

noncomputable section

namespace Sandwich

open CompactIncidence Complexity ConditionalCounting Encodings CubeCovers Matrix

/-- Rounding a point of `[0, 1]^d` down to the grid of mesh `2⁻q` stays in the cube, moves each
coordinate by at most `2⁻q`, and fixes the endpoints `0` and `1`. -/
theorem shnp_round {d : ℕ} (q : ℕ) (x0 : Fin d → ℝ) (hx0 : ∀ i, 0 ≤ x0 i ∧ x0 i ≤ 1) :
    (∀ i, ⌊x0 i * 2 ^ q⌋₊ ≤ 2 ^ q) ∧
      ‖(fun i => ((⌊x0 i * 2 ^ q⌋₊ : ℤ) : ℝ) / (2 : ℝ) ^ q) - x0‖ ≤ ((2 : ℝ) ^ q)⁻¹ ∧
      (∀ i, x0 i = 0 → ⌊x0 i * 2 ^ q⌋₊ = 0) ∧ (∀ i, x0 i = 1 → ⌊x0 i * 2 ^ q⌋₊ = 2 ^ q) := by
  have hq : (0 : ℝ) < 2 ^ q := by positivity
  refine ⟨fun i => ?_, ?_, fun i h => by simp [h], fun i h => ?_⟩
  · have h1 : (⌊x0 i * 2 ^ q⌋₊ : ℝ) ≤ x0 i * 2 ^ q :=
      Nat.floor_le (mul_nonneg (hx0 i).1 hq.le)
    have h2 : x0 i * 2 ^ q ≤ 2 ^ q := by nlinarith [(hx0 i).2]
    exact_mod_cast h1.trans h2
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    have h1 : (⌊x0 i * 2 ^ q⌋₊ : ℝ) ≤ x0 i * 2 ^ q :=
      Nat.floor_le (mul_nonneg (hx0 i).1 hq.le)
    have h2 : x0 i * 2 ^ q < ⌊x0 i * 2 ^ q⌋₊ + 1 := Nat.lt_floor_add_one _
    simp only [Pi.sub_apply, Int.cast_natCast, Real.norm_eq_abs]
    have e1 : (⌊x0 i * 2 ^ q⌋₊ : ℝ) / 2 ^ q ≤ x0 i := by rw [div_le_iff₀ hq]; exact h1
    have e2 : x0 i ≤ (⌊x0 i * 2 ^ q⌋₊ : ℝ) / 2 ^ q + ((2 : ℝ) ^ q)⁻¹ := by
      rw [← one_div, ← add_div, le_div_iff₀ hq]
      exact h2.le
    rw [abs_le]
    constructor <;> linarith [inv_pos.mpr hq]
  · rw [h, one_mul]
    exact_mod_cast Nat.floor_natCast (R := ℝ) (2 ^ q)

/-- The analytic core of completeness: a nearby grid point inherits the value bound and the
least-expansion bound, with the evaluation errors included. -/
theorem shnp_complete_core {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ} (hF : Differentiable ℝ F)
    {K : ℝ} (hK : ∀ x, ‖fderiv ℝ F x‖ ≤ K)
    (hL : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ K * ‖x - y‖)
    (data : RationalAffineData d) (x x0 t : Fin d → ℝ) {ε δ c σ : ℝ}
    (hv : ‖F x - data.realValue‖ ≤ ε) (hD : ‖fderiv ℝ F x - data.realLinear‖ ≤ ε)
    (hx : ‖x - x0‖ ≤ δ) (hyt : ‖F x0 - t‖ ≤ σ) (h1 : σ + ε + K * δ ≤ c)
    (h2 : σ + d * (K * δ + ε) ≤ c) :
    (∀ i, |(data.value i : ℝ) - t i| ≤ c) ∧
      (NearSingular (euclideanLiftDerivative F x0) σ →
        ∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧ ‖toEuclideanLin (shnpMatrix data) e‖ ≤ c) := by
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
  have hmv : ‖F x - F x0‖ ≤ K * ‖x - x0‖ :=
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hF y) (fun y _ => hK y)
      (Set.mem_univ x0) (Set.mem_univ x)
  constructor
  · intro i
    have hnorm : ‖data.realValue - t‖ ≤ c := by
      calc
        ‖data.realValue - t‖ = ‖(F x0 - t) + (data.realValue - F x) + (F x - F x0)‖ := by
          abel_nf
        _ ≤ ‖F x0 - t‖ + ‖data.realValue - F x‖ + ‖F x - F x0‖ := norm_add₃_le
        _ ≤ σ + ε + K * δ := by
          rw [norm_sub_rev data.realValue]
          gcongr
          exact hmv.trans (mul_le_mul_of_nonneg_left hx hK0)
        _ ≤ c := h1
    have hi := norm_le_pi_norm (data.realValue - t) i
    rw [Pi.sub_apply, Real.norm_eq_abs] at hi
    exact hi.trans hnorm
  · rintro ⟨e, he, hDe⟩
    refine ⟨e, he, ?_⟩
    rw [euclideanLiftDerivative_apply (hF x0)] at hDe
    have hsplit : data.realLinear (WithLp.ofLp e) = fderiv ℝ F x0 (WithLp.ofLp e) +
        (fderiv ℝ F x - fderiv ℝ F x0) (WithLp.ofLp e) +
          (data.realLinear - fderiv ℝ F x) (WithLp.ofLp e) := by
      simp
    have hdiff : ‖fderiv ℝ F x - fderiv ℝ F x0‖ ≤ K * δ :=
      (hL x x0).trans (mul_le_mul_of_nonneg_left hx hK0)
    have hev : ‖data.realLinear - fderiv ℝ F x‖ ≤ ε := by rwa [norm_sub_rev]
    rw [toEuclideanLin_shnpMatrix, hsplit, WithLp.toLp_add, WithLp.toLp_add]
    calc
      _ ≤ ‖WithLp.toLp 2 (fderiv ℝ F x0 (WithLp.ofLp e))‖ +
          ‖WithLp.toLp 2 ((fderiv ℝ F x - fderiv ℝ F x0) (WithLp.ofLp e))‖ +
          ‖WithLp.toLp 2 ((data.realLinear - fderiv ℝ F x) (WithLp.ofLp e))‖ := norm_add₃_le
      _ ≤ σ + d * (K * δ) + d * ε :=
        add_le_add (add_le_add hDe (norm_toLp_apply_le _ hdiff e he))
          (norm_toLp_apply_le _ hev e he)
      _ = σ + d * (K * δ + ε) := by ring
      _ ≤ c := h2

/-- **Completeness of the certificate test.** If `t` is within `τ / 4` of the exceptional set at
tolerance `τ / 4`, with `τ = 2⁻ᵀ`, then some grid point passes the test. -/
theorem shnpPasses_complete (z : List Bool) (hz : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (hn : 0 < inputDimension z) (T : ℕ)
    (t : Fin (coordinateDimension (inputDimension z)) → ℝ)
    (y : Fin (coordinateDimension (inputDimension z)) → ℝ)
    (hy : y ∈ conditionalExceptionalValues z hz hb (((2 : ℝ) ^ T)⁻¹ / 4))
    (hyt : ‖y - t‖ ≤ ((2 : ℝ) ^ T)⁻¹ / 4) :
    ∃ k, ShnpPasses z T t k := by
  have hF := (contDiff_schubertCoords 1 (inputPermutation 0 z hz) (inputPermutation 1 z hz)
    (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)).differentiable (by norm_num)
  obtain ⟨x0, hx0, rfl, hcase⟩ : ∃ x0 ∈ axisCube (fun _ => 0) 1,
      schubertCoords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
        (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb) x0 = y ∧
      (x0 ∈ conditionalRadialBoundary (inputDimension z) ∨
        NearSingular (euclideanLiftDerivative (schubertCoords (inputPermutation 0 z hz)
          (inputPermutation 1 z hz) (inputPermutation 2 z hz)
          ((inputIsBalanced_iff z hz).mp hb)) x0) (((2 : ℝ) ^ T)⁻¹ / 4)) := by
    rcases hy with ⟨x0, hx0, rfl⟩ | ⟨x0, ⟨hx0, hs⟩, rfl⟩
    · exact ⟨x0, hx0.1, rfl, Or.inl hx0⟩
    · exact ⟨x0, hx0, rfl, Or.inr hs⟩
  have hx01 := (mem_axisCube_zero_one x0).mp hx0
  obtain ⟨hk, hround, hzero, hone⟩ :=
    shnp_round (shnpGridExponent (coordinateDimension (inputDimension z)) T) x0 hx01
  refine ⟨fun i => ⌊x0 i * 2 ^ shnpGridExponent (coordinateDimension (inputDimension z)) T⌋₊,
    hk, ?_⟩
  have hacc := dyadicCenterData_accurate z hz hb hn
    (shnpGridExponent (coordinateDimension (inputDimension z)) T)
    (shnpGridExponent (coordinateDimension (inputDimension z)) T)
    fun i => (⌊x0 i * 2 ^ shnpGridExponent (coordinateDimension (inputDimension z)) T⌋₊ : ℤ)
  obtain ⟨hv, hd, -⟩ := hacc
  have hbound := analytic_bounds_global (inputDimension z) (inputPermutation 0 z hz)
    (inputPermutation 1 z hz) (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)
  have hbudget := shnp_budget (coordinateDimension (inputDimension z)) T
  have hεδ := shnp_evalError_le (shnpGridExponent (coordinateDimension (inputDimension z)) T)
  have hε0 : (0 : ℝ) ≤ ((dyadicCubeEvalError
      (shnpGridExponent (coordinateDimension (inputDimension z)) T) : ℚ) : ℝ) := by
    simp only [dyadicCubeEvalError, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]
    positivity
  have hd0 : (0 : ℝ) ≤ (coordinateDimension (inputDimension z) : ℕ) := Nat.cast_nonneg _
  have hK : (0 : ℝ) ≤ 10 ^ 6 * ((coordinateDimension (inputDimension z) : ℕ) : ℝ) ^ 3 := by
    positivity
  have hδ0 : (0 : ℝ) ≤ ((2 : ℝ) ^ shnpGridExponent
      (coordinateDimension (inputDimension z)) T)⁻¹ := by positivity
  have hhalf : ((2 : ℝ) ^ (T + 1))⁻¹ = ((2 : ℝ) ^ T)⁻¹ / 4 + ((2 : ℝ) ^ T)⁻¹ / 4 := by
    rw [pow_succ, mul_inv]
    ring
  have hsum : ((dyadicCubeEvalError
      (shnpGridExponent (coordinateDimension (inputDimension z)) T) : ℚ) : ℝ) +
      10 ^ 6 * ((coordinateDimension (inputDimension z) : ℕ) : ℝ) ^ 3 *
        ((2 : ℝ) ^ shnpGridExponent (coordinateDimension (inputDimension z)) T)⁻¹ ≤
      (10 ^ 6 * ((coordinateDimension (inputDimension z) : ℕ) : ℝ) ^ 3 + 1) *
        ((2 : ℝ) ^ shnpGridExponent (coordinateDimension (inputDimension z)) T)⁻¹ := by
    nlinarith
  have hb1 : (10 ^ 6 * ((coordinateDimension (inputDimension z) : ℕ) : ℝ) ^ 3 + 1) *
      ((2 : ℝ) ^ shnpGridExponent (coordinateDimension (inputDimension z)) T)⁻¹ ≤
      ((2 : ℝ) ^ T)⁻¹ / 4 := by
    refine le_trans ?_ hbudget
    have := mul_nonneg (add_nonneg hK zero_le_one) hδ0
    nlinarith
  have hb2 : ((coordinateDimension (inputDimension z) : ℕ) : ℝ) *
      ((10 ^ 6 * ((coordinateDimension (inputDimension z) : ℕ) : ℝ) ^ 3) *
        ((2 : ℝ) ^ shnpGridExponent (coordinateDimension (inputDimension z)) T)⁻¹ +
        ((dyadicCubeEvalError
          (shnpGridExponent (coordinateDimension (inputDimension z)) T) : ℚ) : ℝ)) ≤
      ((2 : ℝ) ^ T)⁻¹ / 4 := by
    refine le_trans ?_ hbudget
    have := mul_nonneg (add_nonneg hK zero_le_one) hδ0
    nlinarith
  obtain ⟨hval, hnear⟩ := shnp_complete_core (c := ((2 : ℝ) ^ (T + 1))⁻¹)
    (σ := ((2 : ℝ) ^ T)⁻¹ / 4) hF (fun x => (hbound x 0).1) (fun x y => (hbound x y).2.1)
    (shnpData z T _) _ x0 t hv hd hround hyt (by rw [hhalf]; linarith)
    (by rw [hhalf]; linarith)
  refine ⟨hval, ?_⟩
  rcases hcase with ⟨-, i, hi, h01⟩ | hs
  · exact Or.inl ⟨i, hi, h01.imp (hzero i) (hone i)⟩
  · exact Or.inr (hnear hs)

end Sandwich
