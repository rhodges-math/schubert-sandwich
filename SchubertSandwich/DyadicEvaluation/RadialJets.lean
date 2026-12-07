import SchubertSandwich.DyadicEvaluation.Products
import SchubertSandwich.RationalRotations.Radial
import SchubertSandwich.RationalRotations.JetCalculus

/-!
# Exact rational radial derivative arrays

The radial values and their first two derivatives at rational arguments form rational second
jets. Casting the arrays to the reals gives the directional Fréchet derivative arrays.
-/

namespace DyadicEvaluation

open RationalRotations

/-- The exact rational value and first two derivatives of the diagonal radial function. -/
def radialAJet (r : ℚ) : SecondJet Unit ℚ :=
  ⟨radialA r, fun _ => radialADeriv r, fun _ _ => radialASecond r⟩

/-- The exact rational value and first two derivatives of the off-diagonal radial function. -/
def radialUJet (r : ℚ) : SecondJet Unit ℚ :=
  ⟨radialU r, fun _ => radialUDeriv r, fun _ _ => radialUSecond r⟩

/-- The rational diagonal radial jet casts to the real derivative array. -/
theorem radialAJet_correct (r : ℚ) :
    (radialAJet r).map (fun q : ℚ => (q : ℝ)) =
      secondJet (fun _ : Unit => (1 : ℝ)) (fun y : ℝ => radialA y) (r : ℝ) := by
  have hfirst : (fun y : ℝ => fderiv ℝ (fun z : ℝ => radialA z) y 1) = radialADeriv := by
    funext y
    exact (hasDerivAt_radialA y).deriv
  apply SecondJet.ext
  · exact (radial_cast r).1
  · intro i
    change ((radialADeriv r : ℚ) : ℝ) = fderiv ℝ (fun y : ℝ => radialA y) (r : ℝ) 1
    rw [fderiv_apply_one_eq_deriv, (hasDerivAt_radialA (r : ℝ)).deriv]
    exact (radial_cast r).2.2.1
  · intro i j
    change ((radialASecond r : ℚ) : ℝ) =
      fderiv ℝ (fun y : ℝ => fderiv ℝ (fun z : ℝ => radialA z) y 1) (r : ℝ) 1
    rw [hfirst, fderiv_apply_one_eq_deriv, (hasDerivAt_radialADeriv (r : ℝ)).deriv]
    exact (radial_cast r).2.2.2.2.1

/-- The rational off-diagonal radial jet casts to the real derivative array. -/
theorem radialUJet_correct (r : ℚ) :
    (radialUJet r).map (fun q : ℚ => (q : ℝ)) =
      secondJet (fun _ : Unit => (1 : ℝ)) (fun y : ℝ => radialU y) (r : ℝ) := by
  have hfirst : (fun y : ℝ => fderiv ℝ (fun z : ℝ => radialU z) y 1) = radialUDeriv := by
    funext y
    exact (hasDerivAt_radialU y).deriv
  apply SecondJet.ext
  · exact (radial_cast r).2.1
  · intro i
    change ((radialUDeriv r : ℚ) : ℝ) = fderiv ℝ (fun y : ℝ => radialU y) (r : ℝ) 1
    rw [fderiv_apply_one_eq_deriv, (hasDerivAt_radialU (r : ℝ)).deriv]
    exact (radial_cast r).2.2.2.1
  · intro i j
    change ((radialUSecond r : ℚ) : ℝ) =
      fderiv ℝ (fun y : ℝ => fderiv ℝ (fun z : ℝ => radialU z) y 1) (r : ℝ) 1
    rw [hfirst, fderiv_apply_one_eq_deriv, (hasDerivAt_radialUDeriv (r : ℝ)).deriv]
    exact (radial_cast r).2.2.2.2.2

/-- All components of the exact real diagonal radial jet are bounded by sixteen. -/
theorem radialAJet_bound (r : ℚ) :
    JetBound ((radialAJet r).map (fun q : ℚ => (q : ℝ))) 16 := by
  refine ⟨?_, fun _ => ?_, fun _ _ => ?_⟩
  · change |((radialA r : ℚ) : ℝ)| ≤ 16
    rw [(radial_cast r).1]
    exact (abs_radialA_le_one (r : ℝ)).trans (by norm_num)
  · change |((radialADeriv r : ℚ) : ℝ)| ≤ 16
    rw [(radial_cast r).2.2.1]
    exact (abs_radialADeriv_le_four (r : ℝ)).trans (by norm_num)
  · change |((radialASecond r : ℚ) : ℝ)| ≤ 16
    rw [(radial_cast r).2.2.2.2.1]
    exact abs_radialASecond_le_sixteen (r : ℝ)

/-- All components of the exact real off-diagonal radial jet are bounded by sixteen. -/
theorem radialUJet_bound (r : ℚ) :
    JetBound ((radialUJet r).map (fun q : ℚ => (q : ℝ))) 16 := by
  refine ⟨?_, fun _ => ?_, fun _ _ => ?_⟩
  · change |((radialU r : ℚ) : ℝ)| ≤ 16
    rw [(radial_cast r).2.1]
    exact (abs_radialU_le_one (r : ℝ)).trans (by norm_num)
  · change |((radialUDeriv r : ℚ) : ℝ)| ≤ 16
    rw [(radial_cast r).2.2.2.1]
    exact (abs_radialUDeriv_le_four (r : ℝ)).trans (by norm_num)
  · change |((radialUSecond r : ℚ) : ℝ)| ≤ 16
    rw [(radial_cast r).2.2.2.2.2]
    exact abs_radialUSecond_le_sixteen (r : ℝ)

end DyadicEvaluation
