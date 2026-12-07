import SchubertSandwich.DyadicEvaluation.Rotations.PolarScalars

/-!
# Products of radial and angular derivative arrays

Off-diagonal polar entries multiply one radial factor by one phase factor. Six guard bits
absorb the product-rule error in every value, first derivative, and mixed second derivative.
-/

namespace DyadicEvaluation

open RationalRotations

/-- The rational derivative array of the off-diagonal radial factor times a phase factor. -/
def polarProductJet (isSin : Bool) (r θ : ℚ) (a : ℕ) : SecondJet (Fin 2) ℚ :=
  jetMul (polarRadialJet true r) (polarAngularJet isSin θ (a + 6))

/-- The exact angular factor and both derivative orders are bounded by sixty-four. -/
theorem polarAngularRealJet_bound (isSin : Bool) (r θ : ℝ) :
    JetBound (secondJet polarDirections (fun y : ℝ × ℝ =>
      if isSin then Real.sin (2 * Real.pi * y.2) else Real.cos (2 * Real.pi * y.2)) (r, θ)) 64 := by
  have hk : |2 * Real.pi| ≤ 8 := by
    rw [abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]
    linarith [Real.pi_lt_four]
  have hk2 : |(2 * Real.pi) ^ 2| ≤ 64 := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hk 2).trans_eq (by norm_num)
  have hfirst {v : ℝ} (hv : |v| ≤ 1) : ‖(2 * Real.pi) * v‖ ≤ 64 :=
    (norm_mul_bound hk hv).trans (by norm_num)
  have hsecond {v : ℝ} (hv : |v| ≤ 1) : ‖-((2 * Real.pi) ^ 2) * v‖ ≤ 64 := by
    rw [neg_mul, norm_neg]
    exact (norm_mul_bound hk2 hv).trans_eq (by norm_num)
  cases isSin
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have heq := secondJet_scalar_linear polarDirections (ContinuousLinearMap.snd ℝ ℝ ℝ)
      hasDerivAt_cos_phase hasDerivAt_cos_phase_first (r, θ)
    change secondJet polarDirections (fun y : ℝ × ℝ => Real.cos (2 * Real.pi * y.2)) (r, θ) =
      liftUnaryJet (polarAngularCoeff ℝ) _ at heq
    rw [heq]
    apply liftUnaryJet_bound abs_polarAngularCoeff_le_one
    refine ⟨(Real.abs_cos_le_one _).trans (by norm_num), fun _ => ?_, fun _ _ => ?_⟩
    · change ‖-(2 * Real.pi) * Real.sin (2 * Real.pi * θ)‖ ≤ 64
      simpa only [neg_mul, norm_neg] using hfirst (Real.abs_sin_le_one _)
    · exact hsecond (Real.abs_cos_le_one _)
  · simp only [↓reduceIte]
    have heq := secondJet_scalar_linear polarDirections (ContinuousLinearMap.snd ℝ ℝ ℝ)
      hasDerivAt_sin_phase hasDerivAt_sin_phase_first (r, θ)
    change secondJet polarDirections (fun y : ℝ × ℝ => Real.sin (2 * Real.pi * y.2)) (r, θ) =
      liftUnaryJet (polarAngularCoeff ℝ) _ at heq
    rw [heq]
    apply liftUnaryJet_bound abs_polarAngularCoeff_le_one
    exact ⟨(Real.abs_sin_le_one _).trans (by norm_num),
      fun _ => hfirst (Real.abs_cos_le_one _), fun _ _ => hsecond (Real.abs_sin_le_one _)⟩

/-- Every real radial-phase product derivative is approximated by the requested binary error. -/
theorem polarProductJet_error (isSin : Bool) (r θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    JetClose ((polarProductJet isSin r θ a).map (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ => radialU y.1 *
        (if isSin then Real.sin (2 * Real.pi * y.2) else Real.cos (2 * Real.pi * y.2)))
        ((r : ℝ), (θ : ℝ))) ((1 / 2 : ℝ) ^ a) := by
  have hr : Differentiable ℝ (fun y : ℝ × ℝ => radialU y.1) :=
    fun y => (hasDerivAt_radialU y.1).differentiableAt.comp y
      (ContinuousLinearMap.fst ℝ ℝ ℝ).differentiableAt
  have hr₂ : Differentiable ℝ (fderiv ℝ (fun y : ℝ × ℝ => radialU y.1)) :=
    differentiable_fderiv_scalar_linear (ContinuousLinearMap.fst ℝ ℝ ℝ)
      hasDerivAt_radialU hasDerivAt_radialUDeriv
  have ha : Differentiable ℝ (fun y : ℝ × ℝ =>
      if isSin then Real.sin (2 * Real.pi * y.2) else Real.cos (2 * Real.pi * y.2)) := by
    cases isSin
    · exact fun y => (hasDerivAt_cos_phase y.2).differentiableAt.comp y
        (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt
    · exact fun y => (hasDerivAt_sin_phase y.2).differentiableAt.comp y
        (ContinuousLinearMap.snd ℝ ℝ ℝ).differentiableAt
  have ha₂ : Differentiable ℝ (fderiv ℝ (fun y : ℝ × ℝ =>
      if isSin then Real.sin (2 * Real.pi * y.2) else Real.cos (2 * Real.pi * y.2))) := by
    cases isSin
    · exact differentiable_fderiv_scalar_linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
        hasDerivAt_cos_phase hasDerivAt_cos_phase_first
    · exact differentiable_fderiv_scalar_linear (ContinuousLinearMap.snd ℝ ℝ ℝ)
        hasDerivAt_sin_phase hasDerivAt_sin_phase_first
  have herr : JetClose ((polarRadialJet true r).map (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ => radialU y.1) ((r : ℝ), (θ : ℝ))) 0 := by
    rw [polarRadialJet_correct]
    exact JetClose.refl _ (le_refl 0)
  have h := jetMul_close (polarRadialJet_bound true r)
    (polarAngularRealJet_bound isSin (r : ℝ) (θ : ℝ)) herr
    (polarAngularJet_error isSin (r : ℝ) θ hθ (a + 6))
  have hbudget : 4 * (16 * (1 / 2 : ℝ) ^ (a + 6) + 0 * 64) = (1 / 2 : ℝ) ^ a := by
    norm_num [pow_add]; ring
  rw [hbudget] at h
  change JetClose ((jetMul _ _).map (Rat.castHom ℝ)) _ _
  rw [jetMul_map, secondJet_mul polarDirections hr ha hr₂ ha₂]
  exact h

end DyadicEvaluation
