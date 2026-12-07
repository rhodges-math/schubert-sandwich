import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.RationalSpec
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.MomentError
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Moment.Budget

/-! # Certified moments at the chosen rational split -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial Classical

/-- The chosen rational contour is evaluated to the common node precision. -/
noncomputable def NeffPanelBudget.evaluateMoment (b : NeffPanelBudget)
    (q : GaussianRational[X]) (s : RationalNeffSplit) (side : Bool) (degree : ℕ)
      : GaussianRational :=
  rationalSplitMoment q side s.center (s.slope b.degree) b.denominator b.startBits
    b.samples b.taylorOrder degree (b.piPrecision + 2)

/-- A certified split gives both the exact and approximate moment envelopes
and the requested dyadic moment accuracy. -/
theorem NeffPanelBudget.certifiedMoment {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (b : NeffPanelBudget) (hn : 0 < b.degree) (hdegree : b.degree = Fintype.card ι)
    {p : ℚ[X]} (hfac : (p.map (Rat.castHom ℝ)).map Complex.ofRealHom = ∏ i, (X - C (roots i)))
    (s : RationalNeffSplit) (hs : s.band < 2 * b.degree + 1) {cap : ℝ}
    (hgeom : NeffSplitGeometry roots ((p.map (Rat.castHom ℝ)).map Complex.ofRealHom)
      s cap ((1 / 2 : ℝ) ^ b.clearanceBits))
    (hcapExp : cap ≤ (2 : ℝ) ^ b.radiusBits) (hbound : ∀ i, ‖roots i‖ ≤ cap)
    (side : Bool) {moment : ℕ} (hmoment : moment ≤ b.degree) :
    let S := {i : ι // splittingCone side (s.center : ℝ) (s.slope b.degree : ℝ) (roots i)}
    let expected := rootPowerSum (fun i : S => roots i.val) moment
    let estimate := GaussianRational.toComplex (b.evaluateMoment
      (p.map (algebraMap ℚ GaussianRational)) s side moment)
    ‖expected‖ ≤ (2 : ℝ) ^ b.momentBits ∧ ‖estimate‖ ≤ (2 : ℝ) ^ b.momentBits ∧
      ‖estimate - expected‖ ≤ (1 / 2 : ℝ) ^ b.momentPrecision := by
  let q := p.map (algebraMap ℚ GaussianRational)
  let P := q.map GaussianRational.toComplex
  let S := {i : ι // splittingCone side (s.center : ℝ) (s.slope b.degree : ℝ) (roots i)}
  let target := rootPowerSum (fun i : S => roots i.val) moment
  let estimate := GaussianRational.toComplex (b.evaluateMoment q s side moment)
  let R := neffGeometricRadius b.denominator b.startBits b.samples
  have hcap : 0 ≤ cap := (abs_nonneg (s.center : ℝ)).trans hgeom.center_limit.le
  have hq : P = C 1 * ∏ i, (X - C (roots i)) := by
    change q.map GaussianRational.toComplex = _
    rw [gaussianPolynomial_realCast, hfac, map_one, one_mul]
  have hq' : P = (p.map (Rat.castHom ℝ)).map Complex.ofRealHom := gaussianPolynomial_realCast p
  have hδ : 0 < (1 / 2 : ℝ) ^ b.startBits / b.denominator := by
    have hd : 0 < b.denominator := by unfold NeffPanelBudget.denominator; positivity
    have hd' : (0 : ℝ) < b.denominator := by exact_mod_cast hd
    positivity
  have hden : 0 < b.denominator := by unfold NeffPanelBudget.denominator; positivity
  obtain ⟨hR, hB, hl⟩ := b.radius_bounds hn hcapExp
  obtain ⟨h₀, h₁, h₂, h₃, hstep, hsmall⟩ := b.slope_spec hn s hs
  have hx (i : ι) : |(roots i).re| ≤ cap := (Complex.abs_re_le_norm _).trans (hbound i)
  have hroot (i : ι) : P.eval (roots i) = 0 := by
    rw [hq, eval_mul, eval_prod]
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) (by simp))
  have hclear (i : ι) : 8 * (1 / 2 : ℝ) ^ b.startBits ≤ ‖(↑(s.center : ℝ) : ℂ) - roots i‖ := by
    rw [b.startBits_scale]
    exact (hgeom.center_clear _ (hq' ▸ hroot i)).le
  have hmid : (s.slope b.degree : ℝ) = ((s.low b.degree : ℝ) + (s.high b.degree : ℝ)) / 2 := by
    unfold RationalNeffSplit.slope
    push_cast
    rfl
  have hv : ∀ i, |(roots i).im| < (s.low b.degree : ℝ) * |(roots i).re - (s.center : ℝ)| ∨
    (s.high b.degree : ℝ) * |(roots i).re - (s.center : ℝ)| < |(roots i).im| := by
    rw [hdegree]
    exact hgeom.vacant
  have he := rationalSplitMoment_error roots 1 one_ne_zero hq side hgeom.center_limit.le h₀ h₁
    h₂ h₃ hmid hden b.startBits b.samples b.taylorOrder moment b.piPrecision hstep hsmall
      hR hx hv hclear
  have heq : (∑ i ∈ univ with splittingCone side (s.center : ℝ) (s.slope b.degree : ℝ) (roots i),
      roots i ^ moment) = target := by
    rw [Finset.sum_subtype (p := fun i => splittingCone side (s.center : ℝ)
      (s.slope b.degree : ℝ) (roots i)) _ (by simp)]
    rfl
  dsimp only at he
  rw [heq] at he
  have hcard : Fintype.card S ≤ b.degree := by
    exact (Fintype.card_subtype_le _).trans hdegree.ge
  have hrootPow (i : S) : ‖roots i.val‖ ≤ (2 : ℝ) ^ b.panelRadiusBits :=
    (hbound i.val).trans (le_trans (le_add_of_nonneg_right (by
      have hr : 0 ≤ R := (mul_nonneg (by norm_num) hcap).trans hR
      positivity)) hB)
  have htarget := norm_rootPowerSum_le_pow (fun i : S => roots i.val) hcard hmoment hrootPow
  have htarget' : ‖target‖ ≤ (2 : ℝ) ^ b.momentBits := by
    refine htarget.trans (pow_le_pow_right₀ (by norm_num) ?_)
    unfold NeffPanelBudget.momentBits
    omega
  have ht := neffTaylorPrecision_enough b.degree moment b.panelRadiusBits b.panelClearanceBits
    b.panelRadiusBits (b.momentPrecision + 1) hmoment
      (show 0 ≤ cap + 8 * R from add_nonneg hcap (mul_nonneg (by norm_num)
        ((mul_nonneg (by norm_num) hcap).trans hR)))
      hδ (show 0 ≤ 6 * R from mul_nonneg (by norm_num)
        ((mul_nonneg (by norm_num) hcap).trans hR)) hB (b.clearance_lower hn) hl
  have hTaylor : (((Fintype.card ι : ℝ) * (cap + 8 * R) ^ moment /
      (2 * ((1 / 2 : ℝ) ^ b.startBits / b.denominator))) * (1 / 2 : ℝ) ^ b.taylorOrder) * (6 * R) ≤
        (1 / 2 : ℝ) ^ (b.momentPrecision + 1) := by
    simpa only [NeffPanelBudget.taylorOrder, Nat.add_assoc, hdegree] using ht
  have htotal : ‖estimate - target‖ ≤ (1 / 2 : ℝ) ^ b.momentPrecision := by
    refine he.trans ((add_le_add hTaylor (b.normalization_small htarget')).trans ?_)
    rw [pow_succ]
    linarith
  obtain ⟨htarget'', hestimate⟩ := b.moment_bounds htarget htotal
  exact ⟨htarget'', hestimate, htotal⟩

end PolynomialSystems
