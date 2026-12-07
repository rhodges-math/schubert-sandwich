import SchubertSandwich.DyadicEvaluation.Rotations.PolarJetBounds
import SchubertSandwich.DyadicEvaluation.Rotations.GlobalAngularData

/-!
# Sparse global approximation and norm estimates

Global source coordinates select local polar or angular directions. Sparse insertion preserves
the proved binary error estimates and the uniform rational table bounds.
-/

namespace DyadicEvaluation

open RationalRotations

/-- Sparse global polar tables retain the local precision-independent norm bound. -/
theorem globalPolarJet_bound (imag : Bool) (r θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1)
    (a radial angular : ℕ) (i j : Fin 2) :
    JetBound ((globalPolarJet imag r θ a radial angular i j).map
      (fun q : ℚ => (q : ℝ))) 4160 := by
  unfold globalPolarJet
  rw [sparseJet_map _ (by simp only [Rat.cast_zero])]
  apply sparseJet_bound
  cases imag
  · exact polarReJet_bound r θ hθ a i j
  · exact polarImJet_bound r θ hθ a i j

/-- Sparse global polar arrays approximate the local block derivative arrays. -/
theorem globalPolarJet_error (imag : Bool) (r θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1)
    (a radial angular : ℕ) (i j : Fin 2) :
    JetClose ((globalPolarJet imag r θ a radial angular i j).map
      (fun q : ℚ => (q : ℝ)))
      (sparseJet (polarDirectionLookup radial angular)
        (secondJet polarDirections (fun y : ℝ × ℝ =>
          if imag then (polarRotation y.1 y.2 i j).im else (polarRotation y.1 y.2 i j).re)
          ((r : ℝ), (θ : ℝ)))) ((1 / 2 : ℝ) ^ a) := by
  unfold globalPolarJet
  rw [sparseJet_map _ (by simp only [Rat.cast_zero])]
  apply sparseJet_close
  cases imag
  · exact polarReJet_error r θ hθ a i j
  · exact polarImJet_error r θ hθ a i j

/-- The univariate angular table inherits the common bound of its lifted angular table. -/
theorem angularJet_bound (isSin : Bool) (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    JetBound ((if isSin then angularSinJet θ a else angularCosJet θ a).map
      (fun q : ℚ => (q : ℝ))) 65 := by
  have h := polarAngularJet_bound isSin θ hθ a
  refine ⟨h.1, fun _ => ?_, fun _ _ => ?_⟩
  · simpa [polarAngularJet, liftUnaryJet, polarAngularCoeff, SecondJet.map] using h.2.1 (1 : Fin 2)
  · simpa [polarAngularJet, liftUnaryJet, polarAngularCoeff, SecondJet.map] using
      h.2.2 (1 : Fin 2) (1 : Fin 2)

/-- A sparse global terminal phase table has a common precision-independent bound. -/
theorem globalAngularJet_bound (isSin : Bool) (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1)
    (a active : ℕ) :
    JetBound ((globalAngularJet isSin θ a active).map (fun q : ℚ => (q : ℝ))) 65 := by
  unfold globalAngularJet
  rw [sparseJet_map _ (by simp only [Rat.cast_zero])]
  exact sparseJet_bound _ (angularJet_bound isSin θ hθ a)

/-- Sparse global terminal phase arrays approximate the corresponding angular jets. -/
theorem globalAngularJet_error (isSin : Bool) (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1)
    (a active : ℕ) :
    JetClose ((globalAngularJet isSin θ a active).map (fun q : ℚ => (q : ℝ)))
      (sparseJet (singleDirectionLookup active)
        (secondJet (fun _ : Unit => (1 : ℝ))
          (fun y : ℝ => if isSin then Real.sin (2 * Real.pi * y)
            else Real.cos (2 * Real.pi * y)) (θ : ℝ))) ((1 / 2 : ℝ) ^ a) := by
  unfold globalAngularJet
  rw [sparseJet_map _ (by simp only [Rat.cast_zero])]
  apply sparseJet_close
  cases isSin
  · exact angularCosJet_error θ hθ a
  · exact angularSinJet_error θ hθ a

end DyadicEvaluation
