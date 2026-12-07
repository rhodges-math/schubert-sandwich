import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.Budget

/-! # Magnitude and clearance envelopes for the geometric panels -/

namespace PolynomialSystems

/-- The geometric panels reach at least four times the cap, with the total
radius bounded by the corresponding sample exponent. -/
theorem NeffPanelBudget.radius_bounds (b : NeffPanelBudget) (hn : 0 < b.degree)
    {cap : ℝ} (hcapExp : cap ≤ (2 : ℝ) ^ b.radiusBits) :
    let R := neffGeometricRadius b.denominator b.startBits b.samples
    4 * cap ≤ R ∧ cap + 8 * R ≤ (2 : ℝ) ^ b.panelRadiusBits ∧
      6 * R ≤ (2 : ℝ) ^ b.panelRadiusBits := by
  let R := neffGeometricRadius b.denominator b.startBits b.samples
  have hn' : 0 < b.denominator := by
    unfold NeffPanelBudget.denominator
    positivity
  have hd : (0 : ℝ) < b.denominator := by exact_mod_cast hn'
  have hd₁ : (1 : ℝ) ≤ b.denominator := by exact_mod_cast hn'
  have hR : 0 < R := by dsimp [R, neffGeometricRadius]; positivity
  have hlo : 4 * cap ≤ R := by
    have h := pow_two_le_neffGeometricRadius hn' b.startBits (b.radiusBits + 2)
    change (2 : ℝ) ^ (b.radiusBits + 2) ≤ R at h
    rw [pow_add] at h
    nlinarith [h, hcapExp]
  have hRhi : R ≤ (2 : ℝ) ^ b.samples := by
    unfold R neffGeometricRadius
    have hsmall : 1 + 1 / (b.denominator : ℝ) ≤ (2 : ℝ) := by
      have h := (div_le_one hd).mpr hd₁
      linarith
    have hcoef : (1 / 2 : ℝ) ^ b.startBits ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    refine (mul_le_of_le_one_left (by positivity) hcoef).trans ?_
    exact pow_le_pow_left₀ (by positivity) hsmall _
  have hpow : (2 : ℝ) ^ b.panelRadiusBits = 16 * (2 : ℝ) ^ b.samples := by
    rw [NeffPanelBudget.panelRadiusBits, pow_add]
    ring
  rw [hpow]
  exact ⟨hlo, by linarith, by linarith⟩

/-- The dyadic clearance exponent covers the smallest panel distance. -/
theorem NeffPanelBudget.clearance_lower (b : NeffPanelBudget) (hn : 0 < b.degree) :
    (1 / 2 : ℝ) ^ b.panelClearanceBits ≤ (1 / 2 : ℝ) ^ b.startBits / b.denominator := by
  have hpos : 0 < b.denominator := by unfold NeffPanelBudget.denominator; positivity
  have hd : (0 : ℝ) < b.denominator := by exact_mod_cast hpos
  have hp : (b.denominator : ℝ) ≤ 2 ^ b.denominator := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := b.denominator))
  have h : (1 / 2 : ℝ) ^ b.denominator ≤ 1 / b.denominator := by
    rw [div_pow, one_pow]
    exact one_div_le_one_div_of_le hd hp
  calc
    _ = (1 / 2 : ℝ) ^ b.startBits * (1 / 2 : ℝ) ^ b.denominator := by
      rw [NeffPanelBudget.panelClearanceBits, pow_add]
    _ ≤ (1 / 2 : ℝ) ^ b.startBits * (1 / b.denominator) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end PolynomialSystems
