import SchubertSandwich.DyadicEvaluation.Products
import SchubertSandwich.DyadicEvaluation.Phases
import SchubertSandwich.DyadicEvaluation.PiFP
import SchubertSandwich.RationalRotations.JetCalculus

/-!
# Certified angular derivative arrays

Rational phase values and a rational approximation to `2*pi` determine the first two angular
derivatives. Eight additional precision bits bound every component of the resulting real jet.
-/

namespace DyadicEvaluation

open RationalRotations

/-- A rational angular-frequency approximation with eight guard bits. -/
def angularFrequencyApprox (a : ℕ) : ℚ := 2 * piDyadicApprox (a + 8)

/-- A rational value and first two derivative approximations for a full-turn sine. -/
def angularSinJet (θ : ℚ) (a : ℕ) : SecondJet Unit ℚ :=
  ⟨(phaseApprox θ (a + 8)).1,
    fun _ => angularFrequencyApprox a * (phaseApprox θ (a + 8)).2,
    fun _ _ => -(angularFrequencyApprox a ^ 2) * (phaseApprox θ (a + 8)).1⟩

/-- A rational value and first two derivative approximations for a full-turn cosine. -/
def angularCosJet (θ : ℚ) (a : ℕ) : SecondJet Unit ℚ :=
  ⟨(phaseApprox θ (a + 8)).2,
    fun _ => -angularFrequencyApprox a * (phaseApprox θ (a + 8)).1,
    fun _ _ => -(angularFrequencyApprox a ^ 2) * (phaseApprox θ (a + 8)).2⟩

/-- The derivative of a full-turn sine is its angular frequency times the cosine. -/
theorem hasDerivAt_sin_phase (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.sin (2 * Real.pi * y))
      (2 * Real.pi * Real.cos (2 * Real.pi * x)) x := by
  have h := (Real.hasDerivAt_sin (2 * Real.pi * x)).comp x
    ((hasDerivAt_id x).const_mul (2 * Real.pi))
  simpa only [Function.comp_def, mul_one, one_mul, mul_comm] using h

/-- The derivative of a full-turn cosine is minus its angular frequency times the sine. -/
theorem hasDerivAt_cos_phase (x : ℝ) :
    HasDerivAt (fun y : ℝ => Real.cos (2 * Real.pi * y))
      (-(2 * Real.pi) * Real.sin (2 * Real.pi * x)) x := by
  have h := (Real.hasDerivAt_cos (2 * Real.pi * x)).comp x
    ((hasDerivAt_id x).const_mul (2 * Real.pi))
  simpa only [Function.comp_def, mul_one, one_mul, mul_comm, neg_mul, mul_neg] using h

/-- The second derivative of a full-turn sine is minus the squared frequency times the sine. -/
theorem hasDerivAt_sin_phase_first (x : ℝ) :
    HasDerivAt (fun y : ℝ => 2 * Real.pi * Real.cos (2 * Real.pi * y))
      (-((2 * Real.pi) ^ 2) * Real.sin (2 * Real.pi * x)) x := by
  have h := (hasDerivAt_cos_phase x).const_mul (2 * Real.pi)
  convert h using 1
  ring

/-- The second derivative of a full-turn cosine is minus the squared frequency times the cosine. -/
theorem hasDerivAt_cos_phase_first (x : ℝ) :
    HasDerivAt (fun y : ℝ => -(2 * Real.pi) * Real.sin (2 * Real.pi * y))
      (-((2 * Real.pi) ^ 2) * Real.cos (2 * Real.pi * x)) x := by
  have h := (hasDerivAt_sin_phase x).const_mul (-(2 * Real.pi))
  convert h using 1
  ring

private theorem angular_frequency_error (a : ℕ) :
    |(angularFrequencyApprox a : ℝ)| ≤ 8 ∧ |2 * Real.pi| ≤ 8 ∧
      |(angularFrequencyApprox a : ℝ) - 2 * Real.pi| ≤ 2 * (1 / 2 : ℝ) ^ (a + 8) := by
  have hpi : |(piDyadicApprox (a + 8) : ℝ)| ≤ 4 := by
    simpa only [Nat.add_assoc] using abs_piDyadicApprox_le_four (a + 5)
  refine ⟨?_, ?_, ?_⟩
  · norm_num only [angularFrequencyApprox, Rat.cast_mul, Rat.cast_ofNat, abs_mul]
    linarith
  · rw [abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    linarith [Real.pi_lt_four]
  · have h := piDyadicApprox_error (a + 8)
    calc
      _ = 2 * |(piDyadicApprox (a + 8) : ℝ) - Real.pi| := by
        push_cast [angularFrequencyApprox]
        rw [← mul_sub, abs_mul]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)

private theorem angular_product_errors {k k₀ v v₀ δ : ℝ}
    (hk : |k| ≤ 8) (hk₀ : |k₀| ≤ 8) (hke : |k - k₀| ≤ 2 * δ)
    (hv : |v - v₀| ≤ δ) (hv₀ : |v₀| ≤ 1) :
    |k * v - k₀ * v₀| ≤ 10 * δ ∧ |k ^ 2 * v - k₀ ^ 2 * v₀| ≤ 96 * δ := by
  have hlinear := norm_mul_error_bound (R := ℝ) hk hv₀ hke hv
  have hsquare := norm_mul_error_bound (R := ℝ) hk hk₀ hke hke
  have hsquare' : |k ^ 2 - k₀ ^ 2| ≤ 32 * δ := by
    have heq : 8 * (2 * δ) + 2 * δ * 8 = 32 * δ := by ring
    rw [heq] at hsquare
    simpa only [Real.norm_eq_abs, ← pow_two] using hsquare
  have hk2 : |k ^ 2| ≤ 64 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg k) hk 2).trans_eq (by norm_num)
  have hquad := norm_mul_error_bound (R := ℝ) hk2 hv₀ hsquare' hv
  exact ⟨hlinear.trans_eq (by ring), hquad.trans_eq (by ring)⟩

private theorem angular_guard_budget (a : ℕ) :
    100 * (1 / 2 : ℝ) ^ (a + 8) ≤ (1 / 2 : ℝ) ^ a := by
  rw [pow_add]
  norm_num
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) a]

/-- The rational sine jet approximates every derivative component to the binary precision. -/
theorem angularSinJet_error (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    JetClose ((angularSinJet θ a).map (fun q : ℚ => (q : ℝ)))
      (secondJet (fun _ : Unit => (1 : ℝ))
        (fun y : ℝ => Real.sin (2 * Real.pi * y)) (θ : ℝ)) ((1 / 2 : ℝ) ^ a) := by
  have hphase := phaseApprox_error θ hθ (a + 8)
  obtain ⟨hk, hk₀, hke⟩ := angular_frequency_error a
  have hprod := angular_product_errors hk hk₀ hke hphase.2
    (Real.abs_cos_le_one (2 * Real.pi * θ))
  have hquad := angular_product_errors hk hk₀ hke hphase.1
    (Real.abs_sin_le_one (2 * Real.pi * θ))
  have hδ : 0 ≤ (1 / 2 : ℝ) ^ (a + 8) := by positivity
  have hfirst : (fun y : ℝ => fderiv ℝ (fun z => Real.sin (2 * Real.pi * z)) y 1) =
      fun y => 2 * Real.pi * Real.cos (2 * Real.pi * y) := by
    funext y
    exact (hasDerivAt_sin_phase y).deriv
  apply JetClose.mono (ε := 100 * (1 / 2 : ℝ) ^ (a + 8)) _ (angular_guard_budget a)
  refine ⟨?_, fun _ => ?_, fun _ _ => ?_⟩
  · exact hphase.1.trans (by nlinarith)
  · change |((angularFrequencyApprox a * (phaseApprox θ (a + 8)).2 : ℚ) : ℝ) -
      fderiv ℝ (fun y => Real.sin (2 * Real.pi * y)) (θ : ℝ) 1| ≤ _
    rw [fderiv_apply_one_eq_deriv, (hasDerivAt_sin_phase (θ : ℝ)).deriv, Rat.cast_mul]
    exact hprod.1.trans (by nlinarith)
  · change |((-(angularFrequencyApprox a ^ 2) * (phaseApprox θ (a + 8)).1 : ℚ) : ℝ) -
      fderiv ℝ (fun y => fderiv ℝ (fun z => Real.sin (2 * Real.pi * z)) y 1) (θ : ℝ) 1| ≤ _
    rw [hfirst, fderiv_apply_one_eq_deriv, (hasDerivAt_sin_phase_first (θ : ℝ)).deriv]
    have h := hquad.2.trans (show 96 * (1 / 2 : ℝ) ^ (a + 8) ≤
      100 * (1 / 2 : ℝ) ^ (a + 8) by nlinarith)
    simpa only [Rat.cast_mul, Rat.cast_neg, Rat.cast_pow, neg_mul, neg_sub_neg,
      abs_sub_comm] using h

/-- The rational cosine jet approximates every derivative component to the binary precision. -/
theorem angularCosJet_error (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    JetClose ((angularCosJet θ a).map (fun q : ℚ => (q : ℝ)))
      (secondJet (fun _ : Unit => (1 : ℝ))
        (fun y : ℝ => Real.cos (2 * Real.pi * y)) (θ : ℝ)) ((1 / 2 : ℝ) ^ a) := by
  have hphase := phaseApprox_error θ hθ (a + 8)
  obtain ⟨hk, hk₀, hke⟩ := angular_frequency_error a
  have hprod := angular_product_errors hk hk₀ hke hphase.1
    (Real.abs_sin_le_one (2 * Real.pi * θ))
  have hquad := angular_product_errors hk hk₀ hke hphase.2
    (Real.abs_cos_le_one (2 * Real.pi * θ))
  have hδ : 0 ≤ (1 / 2 : ℝ) ^ (a + 8) := by positivity
  have hfirst : (fun y : ℝ => fderiv ℝ (fun z => Real.cos (2 * Real.pi * z)) y 1) =
      fun y => -(2 * Real.pi) * Real.sin (2 * Real.pi * y) := by
    funext y
    exact (hasDerivAt_cos_phase y).deriv
  apply JetClose.mono (ε := 100 * (1 / 2 : ℝ) ^ (a + 8)) _ (angular_guard_budget a)
  refine ⟨?_, fun _ => ?_, fun _ _ => ?_⟩
  · exact hphase.2.trans (by nlinarith)
  · change |((-angularFrequencyApprox a * (phaseApprox θ (a + 8)).1 : ℚ) : ℝ) -
      fderiv ℝ (fun y => Real.cos (2 * Real.pi * y)) (θ : ℝ) 1| ≤ _
    rw [fderiv_apply_one_eq_deriv, (hasDerivAt_cos_phase (θ : ℝ)).deriv]
    have h := hprod.1.trans (show 10 * (1 / 2 : ℝ) ^ (a + 8) ≤
      100 * (1 / 2 : ℝ) ^ (a + 8) by nlinarith)
    simpa only [Rat.cast_mul, Rat.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm] using h
  · change |((-(angularFrequencyApprox a ^ 2) * (phaseApprox θ (a + 8)).2 : ℚ) : ℝ) -
      fderiv ℝ (fun y => fderiv ℝ (fun z => Real.cos (2 * Real.pi * z)) y 1) (θ : ℝ) 1| ≤ _
    rw [hfirst, fderiv_apply_one_eq_deriv, (hasDerivAt_cos_phase_first (θ : ℝ)).deriv]
    have h := hquad.2.trans (show 96 * (1 / 2 : ℝ) ^ (a + 8) ≤
      100 * (1 / 2 : ℝ) ^ (a + 8) by nlinarith)
    simpa only [Rat.cast_mul, Rat.cast_neg, Rat.cast_pow, neg_mul, neg_sub_neg,
      abs_sub_comm] using h

end DyadicEvaluation
