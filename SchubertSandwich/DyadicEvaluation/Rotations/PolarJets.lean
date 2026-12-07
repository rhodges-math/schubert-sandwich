import SchubertSandwich.RationalRotations.Block
import SchubertSandwich.DyadicEvaluation.Rotations.PolarProducts
import Mathlib.Tactic.FinCases

/-!
# Certified polar rotation derivative tables

The real and imaginary matrix entries use exact radial jets and guarded radial-phase product
jets. Every table component approximates the corresponding directional derivative of the shared
polar rotation block, through mixed derivative order two.
-/

namespace DyadicEvaluation

open RationalRotations

/-- Rational real-entry derivative arrays for a polar rotation block. -/
def polarReJet (r θ : ℚ) (a : ℕ) : Matrix (Fin 2) (Fin 2) (SecondJet (Fin 2) ℚ) :=
  !![polarRadialJet false r, (polarProductJet false r θ a).map Neg.neg;
    polarProductJet false r θ a, polarRadialJet false r]

/-- Rational imaginary-entry derivative arrays for a polar rotation block. -/
def polarImJet (r θ : ℚ) (a : ℕ) : Matrix (Fin 2) (Fin 2) (SecondJet (Fin 2) ℚ) :=
  !![⟨0, fun _ => 0, fun _ _ => 0⟩, polarProductJet true r θ a;
    polarProductJet true r θ a, ⟨0, fun _ => 0, fun _ _ => 0⟩]

/-- Every real rotation-entry derivative through order two has the requested binary error. -/
theorem polarReJet_error (r θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) (i j : Fin 2) :
    JetClose ((polarReJet r θ a i j).map (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ => (polarRotation y.1 y.2 i j).re)
        ((r : ℝ), (θ : ℝ))) ((1 / 2 : ℝ) ^ a) := by
  have hε : 0 ≤ (1 / 2 : ℝ) ^ a := by positivity
  fin_cases i <;> fin_cases j
  · have hfun : (fun y : ℝ × ℝ => (polarRotation y.1 y.2 0 0).re) =
        fun y => radialA y.1 := by
      funext y
      exact congrFun (congrFun (polarRotation_re y.1 y.2) 0) 0
    change JetClose ((polarRadialJet false r).map (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ => (polarRotation y.1 y.2 0 0).re)
        ((r : ℝ), (θ : ℝ))) _
    have hc := polarRadialJet_correct false r (θ : ℝ)
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    rw [hfun, ← hc]
    exact JetClose.refl _ hε
  · have hfun : (fun y : ℝ × ℝ => (polarRotation y.1 y.2 0 1).re) =
        fun y => -(radialU y.1 * Real.cos (2 * Real.pi * y.2)) := by
      funext y
      have h : (polarRotation y.1 y.2 0 1).re =
          -radialU y.1 * Real.cos (2 * Real.pi * y.2) :=
        congrFun (congrFun (polarRotation_re y.1 y.2) 0) 1
      simpa only [neg_mul] using h
    have hcast : ((polarProductJet false r θ a).map Neg.neg).map (fun q : ℚ => (q : ℝ)) =
        ((polarProductJet false r θ a).map (fun q : ℚ => (q : ℝ))).map Neg.neg := by
      ext <;> simp only [SecondJet.map, Rat.cast_neg]
    change JetClose (((polarProductJet false r θ a).map Neg.neg).map
      (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ => (polarRotation y.1 y.2 0 1).re)
        ((r : ℝ), (θ : ℝ))) _
    rw [hfun, secondJet_neg, hcast]
    exact (polarProductJet_error false r θ hθ a).neg
  · have hfun : (fun y : ℝ × ℝ => (polarRotation y.1 y.2 1 0).re) =
        fun y => radialU y.1 * Real.cos (2 * Real.pi * y.2) := by
      funext y
      exact congrFun (congrFun (polarRotation_re y.1 y.2) 1) 0
    change JetClose ((polarProductJet false r θ a).map (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ => (polarRotation y.1 y.2 1 0).re)
        ((r : ℝ), (θ : ℝ))) _
    rw [hfun]
    exact polarProductJet_error false r θ hθ a
  · have hfun : (fun y : ℝ × ℝ => (polarRotation y.1 y.2 1 1).re) =
        fun y => radialA y.1 := by
      funext y
      exact congrFun (congrFun (polarRotation_re y.1 y.2) 1) 1
    change JetClose ((polarRadialJet false r).map (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ => (polarRotation y.1 y.2 1 1).re)
        ((r : ℝ), (θ : ℝ))) _
    have hc := polarRadialJet_correct false r (θ : ℝ)
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    rw [hfun, ← hc]
    exact JetClose.refl _ hε

/-- Every imaginary rotation-entry derivative through order two has binary error. -/
theorem polarImJet_error (r θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) (i j : Fin 2) :
    JetClose ((polarImJet r θ a i j).map (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ => (polarRotation y.1 y.2 i j).im)
        ((r : ℝ), (θ : ℝ))) ((1 / 2 : ℝ) ^ a) := by
  have hε : 0 ≤ (1 / 2 : ℝ) ^ a := by positivity
  fin_cases i <;> fin_cases j
  · have hfun : (fun y : ℝ × ℝ => (polarRotation y.1 y.2 0 0).im) = fun _ => (0 : ℝ) := by
      funext y
      exact congrFun (congrFun (polarRotation_im y.1 y.2) 0) 0
    change JetClose ((⟨0, fun _ => 0, fun _ _ => 0⟩ : SecondJet (Fin 2) ℚ).map
      (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ => (polarRotation y.1 y.2 0 0).im)
        ((r : ℝ), (θ : ℝ))) _
    rw [hfun, secondJet_const]
    simpa only [SecondJet.map, Rat.cast_zero] using
      (JetClose.refl (⟨0, fun _ => 0, fun _ _ => 0⟩ : SecondJet (Fin 2) ℝ) hε)
  · have hfun : (fun y : ℝ × ℝ => (polarRotation y.1 y.2 0 1).im) =
        fun y => radialU y.1 * Real.sin (2 * Real.pi * y.2) := by
      funext y
      exact congrFun (congrFun (polarRotation_im y.1 y.2) 0) 1
    change JetClose ((polarProductJet true r θ a).map (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ => (polarRotation y.1 y.2 0 1).im)
        ((r : ℝ), (θ : ℝ))) _
    rw [hfun]
    exact polarProductJet_error true r θ hθ a
  · have hfun : (fun y : ℝ × ℝ => (polarRotation y.1 y.2 1 0).im) =
        fun y => radialU y.1 * Real.sin (2 * Real.pi * y.2) := by
      funext y
      exact congrFun (congrFun (polarRotation_im y.1 y.2) 1) 0
    change JetClose ((polarProductJet true r θ a).map (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ => (polarRotation y.1 y.2 1 0).im)
        ((r : ℝ), (θ : ℝ))) _
    rw [hfun]
    exact polarProductJet_error true r θ hθ a
  · have hfun : (fun y : ℝ × ℝ => (polarRotation y.1 y.2 1 1).im) = fun _ => (0 : ℝ) := by
      funext y
      exact congrFun (congrFun (polarRotation_im y.1 y.2) 1) 1
    change JetClose ((⟨0, fun _ => 0, fun _ _ => 0⟩ : SecondJet (Fin 2) ℚ).map
      (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ => (polarRotation y.1 y.2 1 1).im)
        ((r : ℝ), (θ : ℝ))) _
    rw [hfun, secondJet_const]
    simpa only [SecondJet.map, Rat.cast_zero] using
      (JetClose.refl (⟨0, fun _ => 0, fun _ _ => 0⟩ : SecondJet (Fin 2) ℝ) hε)

end DyadicEvaluation
