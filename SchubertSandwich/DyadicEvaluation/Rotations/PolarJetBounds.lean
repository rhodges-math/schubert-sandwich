import SchubertSandwich.DyadicEvaluation.Rotations.PolarJets

/-!
# Uniform bounds for rational polar derivative tables

The exact angular jet has bound sixty-four and the certified approximation adds at most one.
Multiplication by the exact radial jet therefore gives a fixed bound independent of precision.
-/

namespace DyadicEvaluation

open RationalRotations

/-- Rational angular derivative tables have a common bound independent of precision. -/
theorem polarAngularJet_bound (isSin : Bool) (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    JetBound ((polarAngularJet isSin θ a).map (fun q : ℚ => (q : ℝ))) 65 := by
  have h := (polarAngularJet_error isSin 0 θ hθ a).bound
    (polarAngularRealJet_bound isSin 0 (θ : ℝ))
  have hpow : (1 / 2 : ℝ) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  exact h.mono (by linarith)

/-- A rational radial-phase product jet has one constant bound through order two. -/
theorem polarProductJet_bound (isSin : Bool) (r θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    JetBound ((polarProductJet isSin r θ a).map (fun q : ℚ => (q : ℝ))) 4160 := by
  change JetBound ((jetMul _ _).map (Rat.castHom ℝ)) _
  rw [jetMul_map]
  exact (jetMul_bound (polarRadialJet_bound true r)
    (polarAngularJet_bound isSin θ hθ (a + 6))).mono (by norm_num)

/-- Every rational real-entry jet has a constant bound independent of matrix coordinates. -/
theorem polarReJet_bound (r θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) (i j : Fin 2) :
    JetBound ((polarReJet r θ a i j).map (fun q : ℚ => (q : ℝ))) 4160 := by
  fin_cases i <;> fin_cases j
  · exact (polarRadialJet_bound false r).mono (by norm_num)
  · have hcast : ((polarProductJet false r θ a).map Neg.neg).map (fun q : ℚ => (q : ℝ)) =
        ((polarProductJet false r θ a).map (fun q : ℚ => (q : ℝ))).map Neg.neg := by
      ext <;> simp only [SecondJet.map, Rat.cast_neg]
    change JetBound (((polarProductJet false r θ a).map Neg.neg).map
      (fun q : ℚ => (q : ℝ))) _
    rw [hcast]
    exact (polarProductJet_bound false r θ hθ a).neg
  · exact polarProductJet_bound false r θ hθ a
  · exact (polarRadialJet_bound false r).mono (by norm_num)

/-- Every rational imaginary-entry jet has the same constant common bound. -/
theorem polarImJet_bound (r θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) (i j : Fin 2) :
    JetBound ((polarImJet r θ a i j).map (fun q : ℚ => (q : ℝ))) 4160 := by
  fin_cases i <;> fin_cases j
  · norm_num [polarImJet, JetBound, SecondJet.map]
  · exact polarProductJet_bound true r θ hθ a
  · exact polarProductJet_bound true r θ hθ a
  · norm_num [polarImJet, JetBound, SecondJet.map]

end DyadicEvaluation
