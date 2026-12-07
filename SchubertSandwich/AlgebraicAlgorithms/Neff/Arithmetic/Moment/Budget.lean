import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.GeometryBudget
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourNewton

/-! # A common error budget for all moments and recovered coefficients -/

namespace PolynomialSystems

open Complex Finset

/-- A power sum with at most n bounded roots has polynomial binary magnitude. -/
theorem norm_rootPowerSum_le_pow {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    {degree radius moment : ℕ} (hdegree : Fintype.card ι ≤ degree) (hmoment : moment ≤ degree)
    (hroot : ∀ i, ‖roots i‖ ≤ (2 : ℝ) ^ radius) :
    ‖rootPowerSum roots moment‖ ≤ (2 : ℝ) ^ (degree + radius * degree) := by
  have hp (i : ι) : ‖roots i ^ moment‖ ≤ ((2 : ℝ) ^ radius) ^ degree := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hroot i) moment).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hmoment)
  have hn : (Fintype.card ι : ℝ) ≤ (2 : ℝ) ^ degree := by
    exact_mod_cast hdegree.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := degree)))
  unfold rootPowerSum
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : ι, ((2 : ℝ) ^ radius) ^ degree := Finset.sum_le_sum fun i _ => hp i
    _ = (Fintype.card ι : ℝ) * ((2 : ℝ) ^ radius) ^ degree := by simp
    _ ≤ _ := by
      rw [pow_add, pow_mul]
      exact mul_le_mul_of_nonneg_right hn (by positivity)

/-- The envelope covers both the exact and approximate moments. -/
theorem NeffPanelBudget.moment_bounds (b : NeffPanelBudget) {target approx : ℂ}
    (hroot : ‖target‖ ≤ (2 : ℝ) ^ (b.degree + b.panelRadiusBits * b.degree))
    (herror : ‖approx - target‖ ≤ (1 / 2 : ℝ) ^ b.momentPrecision) :
    ‖target‖ ≤ (2 : ℝ) ^ b.momentBits ∧ ‖approx‖ ≤ (2 : ℝ) ^ b.momentBits := by
  have hsmall : (1 / 2 : ℝ) ^ b.momentPrecision ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have htot := norm_add_le (approx - target) target
  rw [sub_add_cancel] at htot
  have hone : (1 : ℝ) ≤ (2 : ℝ) ^ (b.degree + b.panelRadiusBits * b.degree) :=
    one_le_pow₀ (by norm_num)
  unfold NeffPanelBudget.momentBits
  rw [pow_add]
  norm_num
  constructor <;> linarith

/-- The allowed normalization error of pi uses at most half of the moment budget. -/
theorem NeffPanelBudget.normalization_small (b : NeffPanelBudget) {target : ℂ}
    (hroot : ‖target‖ ≤ (2 : ℝ) ^ b.momentBits) :
    ((1 / 2 : ℝ) ^ b.piPrecision / 2) * ‖target‖ ≤ (1 / 2 : ℝ) ^ (b.momentPrecision + 1) := by
  calc
    _ ≤ ((1 / 2 : ℝ) ^ b.piPrecision / 2) * (2 : ℝ) ^ b.momentBits :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = _ := by
      unfold NeffPanelBudget.piPrecision
      rw [pow_add, pow_succ]
      have he : (1 / 2 : ℝ) ^ b.momentBits * (2 : ℝ) ^ b.momentBits = 1 := by
        rw [← mul_pow]
        norm_num
      linear_combination ((1 / 2 : ℝ) ^ b.momentPrecision / 2) * he

/-- Newton recovery amplifies the moment errors by less than the
budget left after dyadic rounding. -/
theorem NeffPanelBudget.reconstruction_small (b : NeffPanelBudget) {degree : ℕ}
    (hdegree : degree ≤ b.degree) :
    (1 / 2 : ℝ) ^ b.roundPrecision +
      (degree : ℝ) * ((2 : ℝ) ^ b.momentBits + 1) ^ degree * (1 / 2 : ℝ) ^ b.momentPrecision ≤
      (1 / 2 : ℝ) ^ b.coefficientBits := by
  let exponent := b.degree + (b.momentBits + 1) * b.degree
  have h₀ : (degree : ℝ) ≤ (2 : ℝ) ^ b.degree := by
    exact_mod_cast hdegree.trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := b.degree)))
  have h₁ : ((2 : ℝ) ^ b.momentBits + 1) ^ degree ≤
      ((2 : ℝ) ^ (b.momentBits + 1)) ^ b.degree := by
    have hone : (1 : ℝ) ≤ (2 : ℝ) ^ b.momentBits := one_le_pow₀ (by norm_num)
    have h : (2 : ℝ) ^ b.momentBits + 1 ≤ (2 : ℝ) ^ (b.momentBits + 1) := by
      rw [pow_succ]
      linarith
    exact (pow_le_pow_left₀ (by positivity) h _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hdegree)
  have h : (degree : ℝ) * ((2 : ℝ) ^ b.momentBits + 1) ^ degree ≤ (2 : ℝ) ^ exponent := by
    dsimp [exponent]
    rw [pow_add, pow_mul]
    exact mul_le_mul h₀ h₁ (by positivity) (by positivity)
  have herror : (2 : ℝ) ^ exponent * (1 / 2 : ℝ) ^ b.momentPrecision =
      (1 / 2 : ℝ) ^ b.coefficientBits / 8 := by
    have he : (2 : ℝ) ^ exponent * (1 / 2 : ℝ) ^ exponent = 1 := by
      rw [← mul_pow]
      norm_num
    unfold NeffPanelBudget.momentPrecision
    rw [show b.coefficientBits + b.degree + (b.momentBits + 1) * b.degree + 3 =
      b.coefficientBits + (exponent + 3) by dsimp [exponent]; omega,
      pow_add, pow_add]
    linear_combination ((1 / 2 : ℝ) ^ b.coefficientBits / 8) * he
  have h' := mul_le_mul_of_nonneg_right h (pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    b.momentPrecision)
  rw [herror] at h'
  rw [NeffPanelBudget.roundPrecision, pow_succ]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) b.coefficientBits]

end PolynomialSystems
