import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.RationalChoice
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.PrecisionBudget

/-! # Polynomial sample and precision budgets for the splitting contours -/

namespace PolynomialSystems

/-- Discrete bounds for evaluating a rational splitting contour. -/
structure NeffPanelBudget where
  /-- Maximum degree of the node polynomial. -/
  degree : ℕ
  /-- Binary exponent of the root clearance scale. -/
  clearanceBits : ℕ
  /-- Binary exponent bounding all real and imaginary root coordinates. -/
  radiusBits : ℕ
  /-- Requested matching radius exponent. -/
  matchingBits : ℕ

/-- The panel radius increment is the reciprocal of this quadratic quantity. -/
def NeffPanelBudget.denominator (b : NeffPanelBudget) : ℕ := 64 * b.degree ^ 2

/-- The panel at the vertex spans one eighth of the clearance scale. -/
def NeffPanelBudget.startBits (b : NeffPanelBudget) : ℕ := b.clearanceBits + 3

/-- The geometric progression reaches at least four times the cap. -/
def NeffPanelBudget.samples (b : NeffPanelBudget) : ℕ :=
  b.denominator * (b.startBits + (b.radiusBits + 2))

/-- A power-of-two bound for all panel neighborhoods and perimeter estimates. -/
def NeffPanelBudget.panelRadiusBits (b : NeffPanelBudget) : ℕ := b.samples + 4

/-- A dyadic lower bound on the distance used for the Taylor remainder. -/
def NeffPanelBudget.panelClearanceBits (b : NeffPanelBudget) : ℕ :=
  b.startBits + b.denominator

/-- Sufficient exponent for the coefficient perturbation at this node. -/
def NeffPanelBudget.coefficientBits (b : NeffPanelBudget) : ℕ :=
  b.degree * (b.radiusBits + b.matchingBits + 1) + 2

/-- A power-of-two envelope on all power sums for the Newton recovery. -/
def NeffPanelBudget.momentBits (b : NeffPanelBudget) : ℕ :=
  b.degree + b.panelRadiusBits * b.degree + 2

/-- Allocate enough moment accuracy for the Newton and rounding errors. -/
def NeffPanelBudget.momentPrecision (b : NeffPanelBudget) : ℕ :=
  b.coefficientBits + b.degree + (b.momentBits + 1) * b.degree + 3

/-- Include the scale of the moment when allocating the normalization error. -/
def NeffPanelBudget.piPrecision (b : NeffPanelBudget) : ℕ := b.momentPrecision + b.momentBits

/-- The polynomial Taylor order for every integral in this node. -/
def NeffPanelBudget.taylorOrder (b : NeffPanelBudget) : ℕ :=
  b.degree + b.panelRadiusBits * b.degree + b.panelClearanceBits +
    b.panelRadiusBits + b.momentPrecision + 1

/-- The target dyadic grid separates the rounding and Newton errors. -/
def NeffPanelBudget.roundPrecision (b : NeffPanelBudget) : ℕ := b.coefficientBits + 1

/-- The start of the geometric sequence is an eighth of the cleared scale. -/
theorem NeffPanelBudget.startBits_scale (b : NeffPanelBudget) :
    8 * (1 / 2 : ℝ) ^ b.startBits = (1 / 2 : ℝ) ^ b.clearanceBits := by
  rw [NeffPanelBudget.startBits, pow_add]
  ring

/-- The geometric panel parameters meet the slope spacing and minimum-slope bounds. -/
theorem NeffPanelBudget.slope_spec (b : NeffPanelBudget) (hn : 0 < b.degree)
    (s : RationalNeffSplit) (hs : s.band < 2 * b.degree + 1) :
    let low := (s.low b.degree : ℝ)
    let high := (s.high b.degree : ℝ)
    let bound := (b.degree : ℝ)⁻¹
    0 ≤ low ∧ low < high ∧ high ≤ bound ∧ bound ≤ 1 ∧
      4 * (1 / (b.denominator : ℝ)) * (1 + bound ^ 2) ≤ (high - low) / 2 ∧
      8 / (b.denominator : ℝ) ≤ (s.slope b.degree : ℝ) := by
  let n := (b.degree : ℝ)
  let D := n * (2 * n + 1)
  let A := 64 * n ^ 2
  have hn' : 0 < n := by change (0 : ℝ) < b.degree; exact_mod_cast hn
  have hn₁ : 1 ≤ n := by change (1 : ℝ) ≤ b.degree; exact_mod_cast hn
  have hden : (b.denominator : ℝ) = A := by push_cast [NeffPanelBudget.denominator, A, n]; rfl
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  rw [RationalNeffSplit.low_cast, RationalNeffSplit.high_cast, hden]
  obtain ⟨hl, hlt, hhi, hb, hstep⟩ := neffGeometricStep_small hn hs
  refine ⟨hl, hlt, hhi, hb, hstep, ?_⟩
  have hD : 0 < D := by dsimp [D]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hcomp : 8 * (2 * D) ≤ A := by
    dsimp [A, D]
    nlinarith [mul_nonneg hn'.le (sub_nonneg.mpr hn₁)]
  change 8 / A ≤ (s.slope b.degree : ℝ)
  have hslope : (s.slope b.degree : ℝ) = ((s.low b.degree : ℝ) + (s.high b.degree : ℝ)) / 2 := by
    unfold RationalNeffSplit.slope
    push_cast
    rfl
  rw [hslope, RationalNeffSplit.low_cast, RationalNeffSplit.high_cast]
  change 8 / A ≤ ((s.band : ℝ) / D + ((s.band : ℝ) + 1) / D) / 2
  have hlo : 8 / A ≤ (1 : ℝ) / (2 * D) := by
    exact (div_le_div_iff₀ hA (by positivity)).mpr (by linarith [hcomp])
  have h₁ : 0 ≤ (s.band : ℝ) / D := by positivity
  have h₂ : (1 : ℝ) / D ≤ ((s.band : ℝ) + 1) / D :=
    div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) s.band]) hD.le
  calc
    8 / A ≤ 1 / (2 * D) := hlo
    _ = (1 / D) / 2 := by rw [_root_.div_div, mul_comm D]
    _ ≤ _ := by linarith only [h₁, h₂]

end PolynomialSystems
