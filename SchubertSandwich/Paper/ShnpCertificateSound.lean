import SchubertSandwich.Paper.DyadicCenterAccuracy
import SchubertSandwich.Paper.ConditionalTargetCharts
import SchubertSandwich.Paper.AnalyticBounds

/-! # Certified grid points for the strong-hardness selection: soundness

A certificate for a word in Appendix A consists of a balanced triple and a point of the closed
source cube whose coordinates are multiples of `2⁻q`. At precision `q` the dyadic evaluation
gives a rational value `y` and a rational Jacobian `M`. The certificate passes when
`‖y - t‖∞ ≤ τ / 2` and either a radial coordinate of the point is `0` or `1`, or some Euclidean
unit vector `e` has `‖M e‖₂ ≤ τ / 2` (`Sandwich.ShnpPasses`). Here `τ = 2⁻ᵀ`.

A passing certificate gives a point of the exceptional set at tolerance `τ` within `τ` of `t`
(`Sandwich.shnpPasses_sound`), as in the soundness paragraph of the proof of
Proposition A.1.

## Departures from the paper

* We work in the lifted source cube `[0,1]^d`, with the angles represented in `[0,1]`, and with
  the global maximum-norm derivative bounds of `Sandwich.analytic_bounds_global`, whose constant
  is `K = 10⁶ d³` rather than the Euclidean constant `K₀ = 10⁶ d²` of Lemma 3.16. Passing
  between the maximum norm and the Euclidean norm costs a factor `√d ≤ d`.
* Accordingly the grid exponent is `q = T + 5d + 24` (`Sandwich.shnpGridExponent`) instead of
  `T + ⌈log (32 d K₀)⌉`: it satisfies `4 (d + 1) (K + 1) ≤ 2^(q - T)`
  (`Sandwich.shnp_constant_le`), which absorbs all the error terms.
* The dyadic evaluation is run at precision `q` in the sense of
  `Sandwich.dyadicCenterData_accurate`, whose error is `2^(-3q) ≤ 2⁻q` in the maximum norm for
  the value and in the maximum operator norm for the Jacobian.
-/

noncomputable section

namespace Sandwich

open CompactIncidence Complexity ConditionalCounting Encodings CubeCovers Matrix

/-- The grid exponent `q = T + 5 d + 24` for the tolerance `2⁻ᵀ` in dimension `d`. -/
def shnpGridExponent (d T : ℕ) : ℕ := T + 5 * d + 24

/-- The serialized integer numerators of a grid point. -/
def shnpPoint {d : ℕ} (k : Fin d → ℕ) : List Bool :=
  DataEncode.bitstringEncode (List.ofFn fun i => (k i : ℤ))

/-- The rational value and Jacobian at the grid point with numerators `k` and denominator
`2 ^ q`, computed at precision `q`. -/
def shnpData (z : List Bool) (T : ℕ) (k : Fin (coordinateDimension (inputDimension z)) → ℕ) :
    RationalAffineData (coordinateDimension (inputDimension z)) :=
  let q := shnpGridExponent (coordinateDimension (inputDimension z)) T
  dyadicCenterData z q q (shnpPoint k)

/-- The real matrix of the rational Jacobian. -/
def shnpMatrix {d : ℕ} (data : RationalAffineData d) : Matrix (Fin d) (Fin d) ℝ :=
  data.linear.map fun r => (r : ℝ)

/-- **The certificate test.** The grid point lies in the source cube, its computed value is
within `τ / 2` of `t`, and either a radial coordinate is at an endpoint or the computed Jacobian
maps some Euclidean unit vector to norm at most `τ / 2`, where `τ = 2⁻ᵀ`. -/
def ShnpPasses (z : List Bool) (T : ℕ) (t : Fin (coordinateDimension (inputDimension z)) → ℝ)
    (k : Fin (coordinateDimension (inputDimension z)) → ℕ) : Prop :=
  let n := inputDimension z
  let q := shnpGridExponent (coordinateDimension n) T
  let data := shnpData z T k
  let c : ℝ := ((2 : ℝ) ^ (T + 1))⁻¹
  (∀ i, k i ≤ 2 ^ q) ∧ (∀ i, |(data.value i : ℝ) - t i| ≤ c) ∧
    ((∃ i : Fin (coordinateDimension n), i.val < n * (n - 1) ∧ (k i = 0 ∨ k i = 2 ^ q)) ∨
      ∃ e : EuclideanSpace ℝ (Fin (coordinateDimension n)), ‖e‖ = 1 ∧
        ‖toEuclideanLin (shnpMatrix data) e‖ ≤ c)

/-- The integer inequality behind the choice of the grid exponent. -/
theorem shnp_constant_le (d : ℕ) : 4 * (d + 1) * (10 ^ 6 * d ^ 3 + 1) ≤ 2 ^ (5 * d + 24) := by
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : d ≤ 2 ^ d := by omega
  have h3 : 1 ≤ (2 ^ d) ^ 3 := Nat.one_le_pow _ _ (Nat.two_pow_pos d)
  calc
    4 * (d + 1) * (10 ^ 6 * d ^ 3 + 1) ≤ 4 * 2 ^ d * (10 ^ 6 * (2 ^ d) ^ 3 + (2 ^ d) ^ 3) := by
      gcongr
    _ = 4000004 * (2 ^ d) ^ 4 := by ring
    _ ≤ 2 ^ 22 * 2 ^ (4 * d) := by rw [← pow_mul, mul_comm d 4]; gcongr; norm_num
    _ = 2 ^ (4 * d + 22) := by rw [pow_add, mul_comm]
    _ ≤ 2 ^ (5 * d + 24) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- The total error budget: `(d + 1) (K + 1) 2⁻q ≤ τ / 4`. -/
theorem shnp_budget (d T : ℕ) :
    ((d : ℝ) + 1) * (10 ^ 6 * (d : ℝ) ^ 3 + 1) * ((2 : ℝ) ^ shnpGridExponent d T)⁻¹ ≤
      ((2 : ℝ) ^ T)⁻¹ / 4 := by
  have hc : (4 : ℝ) * ((d : ℝ) + 1) * (10 ^ 6 * (d : ℝ) ^ 3 + 1) ≤ 2 ^ (5 * d + 24) := by
    exact_mod_cast shnp_constant_le d
  have hq : (2 : ℝ) ^ shnpGridExponent d T = 2 ^ T * 2 ^ (5 * d + 24) := by
    rw [shnpGridExponent, add_assoc, pow_add]
  have hA : (0 : ℝ) < 2 ^ T := by positivity
  have hB : (0 : ℝ) < 2 ^ (5 * d + 24) := by positivity
  rw [hq, mul_inv, ← mul_assoc, div_eq_mul_inv]
  calc
    ((d : ℝ) + 1) * (10 ^ 6 * (d : ℝ) ^ 3 + 1) * ((2 : ℝ) ^ T)⁻¹ * ((2 : ℝ) ^ (5 * d + 24))⁻¹ =
        ((2 : ℝ) ^ T)⁻¹ * (((d : ℝ) + 1) * (10 ^ 6 * (d : ℝ) ^ 3 + 1) /
          (2 : ℝ) ^ (5 * d + 24)) := by ring
    _ ≤ ((2 : ℝ) ^ T)⁻¹ * 4⁻¹ := by
      gcongr
      rw [div_le_iff₀ hB]
      linarith

/-- The evaluation error at precision `q` is at most `2⁻q`. -/
theorem shnp_evalError_le (q : ℕ) :
    ((dyadicCubeEvalError q : ℚ) : ℝ) ≤ ((2 : ℝ) ^ q)⁻¹ := by
  simp only [dyadicCubeEvalError, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))

/-- The square root of a natural number is at most the number. -/
theorem sqrt_natCast_le_self (d : ℕ) : Real.sqrt (d : ℝ) ≤ d := by
  have hsq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    exact_mod_cast (show d ≤ d ^ 2 by simpa only [pow_two] using Nat.le_mul_self d)
  exact Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, hsq⟩

/-- The interpreted rational Jacobian acts on Euclidean vectors as its real matrix. -/
theorem toEuclideanLin_shnpMatrix {d : ℕ} (data : RationalAffineData d)
    (e : EuclideanSpace ℝ (Fin d)) :
    toEuclideanLin (shnpMatrix data) e = WithLp.toLp 2 (data.realLinear (WithLp.ofLp e)) := by
  change WithLp.toLp 2 (shnpMatrix data *ᵥ WithLp.ofLp e) = _
  congr 1

/-- The Euclidean derivative is the ordinary derivative read in Euclidean coordinates. -/
theorem euclideanLiftDerivative_apply {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ} {x : Fin d → ℝ}
    (hF : DifferentiableAt ℝ F x) (e : EuclideanSpace ℝ (Fin d)) :
    euclideanLiftDerivative F x e = WithLp.toLp 2 (fderiv ℝ F x (WithLp.ofLp e)) := by
  have h := fderiv_toLp_two_apply hF (WithLp.ofLp e)
  rw [WithLp.toLp_ofLp] at h
  exact h

/-- A Euclidean vector bounds its maximum norm. -/
theorem norm_ofLp_le_of_euclidean {d : ℕ} (e : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.ofLp e‖ ≤ ‖e‖ := by
  simpa only [WithLp.toLp_ofLp] using norm_toLp_two_ge (WithLp.ofLp e)

/-- A linear map with small maximum operator norm moves a Euclidean unit vector by little in the
Euclidean norm. -/
theorem norm_toLp_apply_le {d : ℕ} (A : (Fin d → ℝ) →L[ℝ] Fin d → ℝ) {ε : ℝ} (hA : ‖A‖ ≤ ε)
    (e : EuclideanSpace ℝ (Fin d)) (he : ‖e‖ = 1) :
    ‖WithLp.toLp 2 (A (WithLp.ofLp e))‖ ≤ d * ε := by
  have hε : 0 ≤ ε := (norm_nonneg A).trans hA
  calc
    ‖WithLp.toLp 2 (A (WithLp.ofLp e))‖ ≤ Real.sqrt d * ‖A (WithLp.ofLp e)‖ := norm_toLp_two_le _
    _ ≤ Real.sqrt d * (‖A‖ * ‖WithLp.ofLp e‖) :=
      mul_le_mul_of_nonneg_left (A.le_opNorm _) (Real.sqrt_nonneg _)
    _ ≤ d * (ε * 1) := by
      gcongr
      · exact sqrt_natCast_le_self d
      · exact (norm_ofLp_le_of_euclidean e).trans_eq he
    _ = d * ε := by ring

/-- Points of the source cube are exactly the coordinatewise points of `[0, 1]`. -/
theorem mem_axisCube_zero_one {d : ℕ} (x : Fin d → ℝ) :
    x ∈ axisCube (fun _ => 0) 1 ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  simp only [axisCube, Set.mem_pi, Set.mem_univ, Set.mem_Icc, zero_add, forall_const]

/-- The analytic core of soundness: the computed value and Jacobian control the true ones. -/
theorem shnp_sound_core {d : ℕ} {F : (Fin d → ℝ) → Fin d → ℝ} (hF : Differentiable ℝ F)
    (data : RationalAffineData d) (x t : Fin d → ℝ) {ε c τ : ℝ} (hc0 : 0 ≤ c)
    (hv : ‖F x - data.realValue‖ ≤ ε) (hD : ‖fderiv ℝ F x - data.realLinear‖ ≤ ε)
    (hc : c + d * ε ≤ τ) (hc' : ε + c ≤ τ) (hval : ∀ i, |(data.value i : ℝ) - t i| ≤ c) :
    ‖F x - t‖ ≤ τ ∧ ((∃ e : EuclideanSpace ℝ (Fin d), ‖e‖ = 1 ∧
      ‖toEuclideanLin (shnpMatrix data) e‖ ≤ c) →
        NearSingular (euclideanLiftDerivative F x) τ) := by
  constructor
  · have hval' : ‖data.realValue - t‖ ≤ c :=
      (pi_norm_le_iff_of_nonneg hc0).mpr fun i => by
        rw [Real.norm_eq_abs]
        exact hval i
    calc
      ‖F x - t‖ = ‖(F x - data.realValue) + (data.realValue - t)‖ := by abel_nf
      _ ≤ ‖F x - data.realValue‖ + ‖data.realValue - t‖ := norm_add_le _ _
      _ ≤ ε + c := add_le_add hv hval'
      _ ≤ τ := hc'
  · rintro ⟨e, he, hMe⟩
    refine ⟨e, he, ?_⟩
    rw [euclideanLiftDerivative_apply (hF x)]
    have hsplit : fderiv ℝ F x (WithLp.ofLp e) =
        data.realLinear (WithLp.ofLp e) + (fderiv ℝ F x - data.realLinear) (WithLp.ofLp e) := by
      simp
    rw [hsplit, WithLp.toLp_add, ← toEuclideanLin_shnpMatrix]
    calc
      _ ≤ ‖toEuclideanLin (shnpMatrix data) e‖ +
          ‖WithLp.toLp 2 ((fderiv ℝ F x - data.realLinear) (WithLp.ofLp e))‖ := norm_add_le _ _
      _ ≤ c + d * ε := add_le_add hMe (norm_toLp_apply_le _ hD e he)
      _ ≤ τ := hc

/-- **Soundness of the certificate test.** A passing certificate gives an exceptional value at
tolerance `τ = 2⁻ᵀ` within `τ` of the target. -/
theorem shnpPasses_sound (z : List Bool) (hz : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (hn : 0 < inputDimension z) (T : ℕ)
    (t : Fin (coordinateDimension (inputDimension z)) → ℝ)
    (k : Fin (coordinateDimension (inputDimension z)) → ℕ) (h : ShnpPasses z T t k) :
    ∃ y ∈ conditionalExceptionalValues z hz hb ((2 : ℝ) ^ T)⁻¹, ‖y - t‖ ≤ ((2 : ℝ) ^ T)⁻¹ := by
  obtain ⟨hk, hval, hsing⟩ := h
  have hacc := dyadicCenterData_accurate z hz hb hn
    (shnpGridExponent (coordinateDimension (inputDimension z)) T)
    (shnpGridExponent (coordinateDimension (inputDimension z)) T) fun i => (k i : ℤ)
  obtain ⟨hv, hd, -⟩ := hacc
  have hF := (contDiff_schubertCoords 1 (inputPermutation 0 z hz) (inputPermutation 1 z hz)
    (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)).differentiable (by norm_num)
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
  have hdε : ((coordinateDimension (inputDimension z) : ℕ) : ℝ) *
      ((dyadicCubeEvalError (shnpGridExponent (coordinateDimension (inputDimension z)) T) : ℚ) :
        ℝ) ≤ ((2 : ℝ) ^ T)⁻¹ / 4 := by
    refine le_trans ?_ hbudget
    calc
      _ ≤ (((coordinateDimension (inputDimension z) : ℕ) : ℝ) + 1) * 1 *
          ((2 : ℝ) ^ shnpGridExponent (coordinateDimension (inputDimension z)) T)⁻¹ := by
        rw [mul_one]
        exact mul_le_mul (by linarith) hεδ hε0 (by linarith)
      _ ≤ _ := by gcongr; linarith
  have hεle : ((dyadicCubeEvalError (shnpGridExponent (coordinateDimension (inputDimension z))
      T) : ℚ) : ℝ) ≤ ((2 : ℝ) ^ T)⁻¹ / 4 := by
    refine le_trans ?_ hbudget
    calc
      _ ≤ 1 * 1 * ((2 : ℝ) ^ shnpGridExponent (coordinateDimension (inputDimension z)) T)⁻¹ := by
        rw [one_mul, one_mul]
        exact hεδ
      _ ≤ _ := by gcongr <;> linarith
  have hhalf : ((2 : ℝ) ^ (T + 1))⁻¹ = ((2 : ℝ) ^ T)⁻¹ / 2 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
  have hτ : (0 : ℝ) ≤ ((2 : ℝ) ^ T)⁻¹ := by positivity
  obtain ⟨hnorm, hnear⟩ := shnp_sound_core (c := ((2 : ℝ) ^ (T + 1))⁻¹)
    (τ := ((2 : ℝ) ^ T)⁻¹) hF (shnpData z T k) _ t (by positivity) hv hd
    (by rw [hhalf]; linarith) (by rw [hhalf]; linarith) hval
  have hx : (fun i => ((k i : ℤ) : ℝ) /
      (2 : ℝ) ^ shnpGridExponent (coordinateDimension (inputDimension z)) T) ∈
        axisCube (fun _ => 0) 1 := by
    refine (mem_axisCube_zero_one _).mpr fun i => ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast hk i
  refine ⟨_, ?_, hnorm⟩
  rcases hsing with ⟨i, hi, hki⟩ | hs
  · refine Or.inl ⟨_, ⟨hx, i, hi, ?_⟩, rfl⟩
    rcases hki with h0 | h1
    · left
      simp [h0]
    · right
      simp only [h1]
      push_cast
      exact div_self (by positivity)
  · exact Or.inr ⟨_, ⟨hx, hnear hs⟩, rfl⟩

end Sandwich
