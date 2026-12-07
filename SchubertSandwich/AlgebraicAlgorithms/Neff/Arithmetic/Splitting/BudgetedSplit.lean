import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.CertifiedFactor
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.RationalExistence

/-! # A deterministic budgeted split for the rational node polynomial -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial ComplexConjugate

/-- The dyadic cap for all centers and current root coordinates. -/
def NeffPanelBudget.cap (b : NeffPanelBudget) : ℚ := (2 : ℚ) ^ b.radiusBits

/-- The rational clearance scale used by the exact center test. -/
def NeffPanelBudget.clearance (b : NeffPanelBudget) : ℚ := (1 / 2 : ℚ) ^ b.clearanceBits

/-- The extreme contour radius, reached by the geometric panels. -/
def NeffPanelBudget.contourRadius (b : NeffPanelBudget) : ℚ :=
  rationalGeometricRadius b.denominator b.startBits b.samples

/-- Shift exponents start below the scale needed for the interior interval. -/
def NeffPanelBudget.firstShift (b : NeffPanelBudget) : ℤ :=
  -(↑(b.clearanceBits + b.degree : ℕ) : ℤ)

/-- Shift exponents extend beyond the radius of all roots. -/
def NeffPanelBudget.lastShift (b : NeffPanelBudget) : ℤ := (↑(b.radiusBits + 1 : ℕ) : ℤ)

/-- The panel radius cap is two raised to the stored radius exponent. -/
@[simp] theorem NeffPanelBudget.cap_cast (b : NeffPanelBudget) : (b.cap : ℝ) = (2 : ℝ) ^
    b.radiusBits := by
  simp [NeffPanelBudget.cap]

/-- The panel clearance is the reciprocal power of two determined by the stored clearance
exponent. -/
@[simp] theorem NeffPanelBudget.clearance_cast (b : NeffPanelBudget) :
    (b.clearance : ℝ) = (1 / 2 : ℝ) ^ b.clearanceBits := by
  unfold NeffPanelBudget.clearance
  push_cast
  rfl

/-- The first shift height is bounded by clearance divided by the degree. -/
theorem NeffPanelBudget.firstShift_le (b : NeffPanelBudget) (hn : 0 < b.degree) :
    (2 : ℝ) ^ b.firstShift ≤ 8 * (b.clearance : ℝ) * (b.degree : ℝ)⁻¹ := by
  have hpos : 0 < (b.degree : ℝ) := by exact_mod_cast hn
  have hdegree : (b.degree : ℝ) ≤ (2 : ℝ) ^ b.degree := by
    exact_mod_cast Nat.le_of_lt (Nat.lt_two_pow_self (n := b.degree))
  have hInv : ((2 : ℝ) ^ b.degree)⁻¹ ≤ (b.degree : ℝ)⁻¹ := by
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le hpos hdegree
  have hpow : 0 ≤ ((2 : ℝ) ^ b.clearanceBits)⁻¹ := by positivity
  have hcoef : ((2 : ℝ) ^ b.clearanceBits)⁻¹ * (b.degree : ℝ)⁻¹ ≤
      8 * ((2 : ℝ) ^ b.clearanceBits)⁻¹ * (b.degree : ℝ)⁻¹ := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  rw [b.clearance_cast, NeffPanelBudget.firstShift, zpow_neg, zpow_natCast, div_pow, one_pow,
    pow_add, mul_inv_rev, mul_comm (((2 : ℝ) ^ b.degree)⁻¹), one_div]
  exact (mul_le_mul_of_nonneg_left hInv hpow).trans hcoef

/-- The last shift height exceeds the maximal shifted coordinates. -/
theorem NeffPanelBudget.lastShift_ge (b : NeffPanelBudget) (hn : 0 < b.degree)
    {radius : ℝ} (hradius : 0 ≤ radius) (hbound : radius ≤ (b.cap : ℝ)) :
    ((b.degree : ℝ)⁻¹ + 1) * radius ≤ (2 : ℝ) ^ b.lastShift := by
  have hOne : (1 : ℝ) ≤ b.degree := by exact_mod_cast hn
  have hInv := inv_le_one_of_one_le₀ hOne
  rw [NeffPanelBudget.lastShift, zpow_natCast, pow_succ, mul_comm ((2 : ℝ) ^ b.radiusBits) 2]
  apply le_trans _ (mul_le_mul_of_nonneg_left (b.cap_cast ▸ hbound) (by norm_num : (0 : ℝ) ≤ 2))
  exact mul_le_mul_of_nonneg_right (by linarith [hInv]) hradius

/-- Select the first tested center and band under the fixed numeric budget. -/
noncomputable def NeffPanelBudget.select (b : NeffPanelBudget) (p : ℚ[X]) : Option
    RationalNeffSplit :=
  chooseRationalNeffSplit p b.firstShift b.lastShift b.cap b.clearance b.contourRadius

/-- A budgeted split evaluates the two rounded factors at the same contour. -/
noncomputable def NeffPanelBudget.split (b : NeffPanelBudget) (p : ℚ[X]) : ℚ[X] × ℚ[X] :=
  match b.select p with
  | none => (1, 1)
  | some s => (b.evaluateFactor p s false, b.evaluateFactor p s true)

/-- A separated input always has a certified split within the explicit budget. -/
theorem NeffPanelBudget.select_spec {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (hinj : Function.Injective roots) (reflect : ι ≃ ι)
    (hconj : ∀ i, roots (reflect i) = conj (roots i))
    (b : NeffPanelBudget) (hn : 2 ≤ b.degree) (hdegree : b.degree = Fintype.card ι)
    {p : ℚ[X]} (hp : IsCoprime (p.map (Rat.castHom ℝ)) (p.map (Rat.castHom ℝ)).derivative)
    (hfac : (p.map (Rat.castHom ℝ)).map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    (hsep : ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).Separable)
    {radius : ℝ} (hradius : 0 ≤ radius) (hbound : ∀ i, ‖roots i‖ ≤ radius)
    (hslack : 16 * (b.clearance : ℝ) ≤ (b.cap : ℝ) - radius)
    (hseparated : ∀ z w : ℂ, ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).eval z = 0 →
      ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).eval w = 0 → z ≠ w →
        160 * (b.clearance : ℝ) < ‖z - w‖) :
    ∃ s, b.select p = some s ∧ s.band < 2 * b.degree + 1 ∧
      NeffSplitGeometry roots ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom) s b.cap
        ((1 / 2 : ℝ) ^ b.clearanceBits) := by
  have hn' : 0 < b.degree := by omega
  have hδ : 0 < (b.clearance : ℝ) := by rw [b.clearance_cast]; positivity
  have hcap : 0 < (b.cap : ℝ) := by rw [b.cap_cast]; positivity
  have hR : 2 * (b.cap : ℝ) < (b.contourRadius : ℝ) := by
    obtain ⟨h, _, _⟩ := b.radius_bounds hn' b.cap_cast.le
    unfold NeffPanelBudget.contourRadius
    rw [rationalGeometricRadius_cast]
    linarith [h, hcap]
  have hShift : b.firstShift ≤ b.lastShift := by
    unfold NeffPanelBudget.firstShift NeffPanelBudget.lastShift
    exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  have hbr : radius ≤ (b.cap : ℝ) := by linarith [hslack, hδ]
  have hFirst : (2 : ℝ) ^ b.firstShift ≤ 8 * (b.clearance : ℝ) * (Fintype.card ι : ℝ)⁻¹ := by
    rw [← hdegree]
    exact b.firstShift_le hn'
  have hLast : ((Fintype.card ι : ℝ)⁻¹ + 1) * radius ≤ (2 : ℝ) ^ b.lastShift := by
    rw [← hdegree]
    exact b.lastShift_ge hn' hradius hbr
  obtain ⟨s, hs⟩ := chooseRationalNeffSplit_exists roots hinj reflect hconj
    (hdegree ▸ hn) hp hfac hsep hδ hradius hR hbound hslack hseparated hShift hFirst hLast
  have hRoots (i : ι) : |(roots i).re| ≤ (b.cap : ℝ) :=
    (Complex.abs_re_le_norm _).trans ((hbound i).trans hbr)
  have hsep' (z w : ℂ) (hz : ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).eval z = 0)
      (hw : ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom).eval w = 0) (hne : z ≠ w) :
      3 * (b.clearance : ℝ) < ‖z - w‖ :=
    (by linarith : 3 * (b.clearance : ℝ) ≤ 160 * (b.clearance : ℝ)).trans_lt
      (hseparated z w hz hw hne)
  obtain ⟨hband, hgeom⟩ := chooseRationalNeffSplit_spec roots hfac hsep hδ hR
    (hdegree ▸ hn') hRoots hsep' hs
  rw [b.clearance_cast] at hgeom
  exact ⟨s, hs, hdegree.symm ▸ hband, hgeom⟩

end PolynomialSystems
