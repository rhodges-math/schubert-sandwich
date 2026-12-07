import SchubertSandwich.DyadicEvaluation.RadialJets
import SchubertSandwich.DyadicEvaluation.Rotations.AngularJets
import SchubertSandwich.DyadicEvaluation.Rotations.JetCoordinates

/-!
# Radial and angular jets in polar coordinates

The radial and angular scalar factors use the two coordinate directions of the real plane.
Their rational jets lift to these directions before the matrix-entry product rules are applied.
-/

namespace DyadicEvaluation

open RationalRotations

/-- The radial coordinate of either polar coordinate direction. -/
def polarRadialCoeff (R : Type*) [Zero R] [One R] (i : Fin 2) : R := if i = 0 then 1 else 0

/-- The angular coordinate of either polar coordinate direction. -/
def polarAngularCoeff (R : Type*) [Zero R] [One R] (i : Fin 2) : R := if i = 0 then 0 else 1

/-- The two standard directions in the radial-angular coordinate plane. -/
def polarDirections (i : Fin 2) : ℝ × ℝ := (polarRadialCoeff ℝ i, polarAngularCoeff ℝ i)

/-- Radial coordinate coefficients commute with every ring homomorphism. -/
theorem polarRadialCoeff_map {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (i : Fin 2) : f (polarRadialCoeff R i) = polarRadialCoeff S i := by
  simp only [polarRadialCoeff]
  split_ifs <;> simp only [map_one, map_zero]

/-- Angular coordinate coefficients commute with every ring homomorphism. -/
theorem polarAngularCoeff_map {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (i : Fin 2) : f (polarAngularCoeff R i) = polarAngularCoeff S i := by
  simp only [polarAngularCoeff]
  split_ifs <;> simp only [map_one, map_zero]

/-- Every radial direction coefficient has magnitude at most one. -/
theorem abs_polarRadialCoeff_le_one (i : Fin 2) : |polarRadialCoeff ℝ i| ≤ 1 := by
  simp only [polarRadialCoeff]
  split_ifs <;> norm_num

/-- Every angular direction coefficient has magnitude at most one. -/
theorem abs_polarAngularCoeff_le_one (i : Fin 2) : |polarAngularCoeff ℝ i| ≤ 1 := by
  simp only [polarAngularCoeff]
  split_ifs <;> norm_num

/-- The exact rational radial jet in both polar coordinate directions. -/
def polarRadialJet (isU : Bool) (r : ℚ) : SecondJet (Fin 2) ℚ :=
  liftUnaryJet (polarRadialCoeff ℚ) (if isU then radialUJet r else radialAJet r)

/-- The rational angular jet in both polar coordinate directions. -/
def polarAngularJet (isSin : Bool) (θ : ℚ) (a : ℕ) : SecondJet (Fin 2) ℚ :=
  liftUnaryJet (polarAngularCoeff ℚ) (if isSin then angularSinJet θ a else angularCosJet θ a)

/-- The rational radial jet casts to the derivative array of its radial scalar function. -/
theorem polarRadialJet_correct (isU : Bool) (r : ℚ) (θ : ℝ) :
    (polarRadialJet isU r).map (fun q : ℚ => (q : ℝ)) =
      secondJet polarDirections
        (fun y : ℝ × ℝ => if isU then radialU y.1 else radialA y.1) ((r : ℝ), θ) := by
  change (liftUnaryJet (polarRadialCoeff ℚ) _).map (Rat.castHom ℝ) = _
  rw [liftUnaryJet_map]
  simp only [polarRadialCoeff_map]
  cases isU
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change liftUnaryJet (polarRadialCoeff ℝ) ((radialAJet r).map (fun q : ℚ => (q : ℝ))) = _
    rw [radialAJet_correct]
    exact (secondJet_scalar_linear_unary polarDirections (ContinuousLinearMap.fst ℝ ℝ ℝ)
      hasDerivAt_radialA hasDerivAt_radialADeriv ((r : ℝ), θ)).symm
  · simp only [↓reduceIte]
    change liftUnaryJet (polarRadialCoeff ℝ) ((radialUJet r).map (fun q : ℚ => (q : ℝ))) = _
    rw [radialUJet_correct]
    exact (secondJet_scalar_linear_unary polarDirections (ContinuousLinearMap.fst ℝ ℝ ℝ)
      hasDerivAt_radialU hasDerivAt_radialUDeriv ((r : ℝ), θ)).symm

/-- Every real radial-jet component is bounded by sixteen. -/
theorem polarRadialJet_bound (isU : Bool) (r : ℚ) :
    JetBound ((polarRadialJet isU r).map (fun q : ℚ => (q : ℝ))) 16 := by
  change JetBound ((liftUnaryJet (polarRadialCoeff ℚ) _).map (Rat.castHom ℝ)) _
  rw [liftUnaryJet_map]
  simp only [polarRadialCoeff_map]
  apply liftUnaryJet_bound abs_polarRadialCoeff_le_one
  cases isU
  · exact radialAJet_bound r
  · exact radialUJet_bound r

/-- Every angular derivative component has the requested binary error in polar directions. -/
theorem polarAngularJet_error (isSin : Bool) (r : ℝ) (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    JetClose ((polarAngularJet isSin θ a).map (fun q : ℚ => (q : ℝ)))
      (secondJet polarDirections (fun y : ℝ × ℝ =>
        if isSin then Real.sin (2 * Real.pi * y.2) else Real.cos (2 * Real.pi * y.2))
        (r, (θ : ℝ))) ((1 / 2 : ℝ) ^ a) := by
  change JetClose ((liftUnaryJet (polarAngularCoeff ℚ) _).map (Rat.castHom ℝ)) _ _
  rw [liftUnaryJet_map]
  simp only [polarAngularCoeff_map]
  cases isSin
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have heq := secondJet_scalar_linear_unary polarDirections (ContinuousLinearMap.snd ℝ ℝ ℝ)
      hasDerivAt_cos_phase hasDerivAt_cos_phase_first (r, (θ : ℝ))
    change secondJet polarDirections (fun y : ℝ × ℝ => Real.cos (2 * Real.pi * y.2))
      (r, (θ : ℝ)) = liftUnaryJet (polarAngularCoeff ℝ)
        (secondJet (fun _ : Unit => (1 : ℝ))
          (fun y : ℝ => Real.cos (2 * Real.pi * y)) (θ : ℝ)) at heq
    rw [heq]
    exact liftUnaryJet_close abs_polarAngularCoeff_le_one (angularCosJet_error θ hθ a)
  · simp only [↓reduceIte]
    have heq := secondJet_scalar_linear_unary polarDirections (ContinuousLinearMap.snd ℝ ℝ ℝ)
      hasDerivAt_sin_phase hasDerivAt_sin_phase_first (r, (θ : ℝ))
    change secondJet polarDirections (fun y : ℝ × ℝ => Real.sin (2 * Real.pi * y.2))
      (r, (θ : ℝ)) = liftUnaryJet (polarAngularCoeff ℝ)
        (secondJet (fun _ : Unit => (1 : ℝ))
          (fun y : ℝ => Real.sin (2 * Real.pi * y)) (θ : ℝ)) at heq
    rw [heq]
    exact liftUnaryJet_close abs_polarAngularCoeff_le_one (angularSinJet_error θ hθ a)

end DyadicEvaluation
