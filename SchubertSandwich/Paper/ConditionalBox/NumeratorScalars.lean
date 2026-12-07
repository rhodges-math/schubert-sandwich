import SchubertSandwich.Paper.ConditionalBox.Angles
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Polynomial numerators for the signed phases and rational radial factors -/

noncomputable section

namespace Sandwich

open CompactIncidence MvPolynomial

private abbrev BoxP (d : ℕ) := MvPolynomial (Fin d) ℂ

/-- The positive quadratic contributed by a used source coordinate. -/
def boxCoordinateQuadratic {d : ℕ} (i : Fin d) : BoxP d := 1 + X i ^ 2

/-- The radial cosine numerator at one source coordinate. -/
def boxRadialNumerator {d : ℕ} (i : Fin d) : BoxP d := 1 - X i ^ 2

/-- The radial sine numerator at one source coordinate. -/
def boxRadialSineNumerator {d : ℕ} (i : Fin d) : BoxP d := C 2 * X i

/-- The signed stereographic numerator, with the conjugate branch for the upper entry. -/
def boxPhaseNumerator {d : ℕ} (negative conjugate : Bool) (i : Fin d) : BoxP d :=
  C (if negative then -1 else 1 : ℂ) *
    (boxRadialNumerator i + C (if conjugate then -(2 * Complex.I) else 2 * Complex.I) * X i)

/-- Evaluating one denominator factor gives a positive quadratic on the real input. -/
theorem boxCoordinateQuadratic_eval {d : ℕ} (i : Fin d) (x : Fin d → ℝ) :
    eval (Complex.ofReal ∘ x) (boxCoordinateQuadratic i) = (1 + (x i : ℂ)^2) := by
  simp [boxCoordinateQuadratic]

/-- Each denominator factor is quadratic. -/
theorem boxCoordinateQuadratic_degree {d : ℕ} (i : Fin d) :
    (boxCoordinateQuadratic i).totalDegree ≤ 2 := by
  exact (totalDegree_add _ _).trans (max_le (by simp) (by rw [totalDegree_X_pow]))

/-- The diagonal radial numerator is quadratic. -/
theorem boxRadialNumerator_degree {d : ℕ} (i : Fin d) :
    (boxRadialNumerator i).totalDegree ≤ 2 := by
  exact (totalDegree_sub _ _).trans (max_le (by simp) (by rw [totalDegree_X_pow]))

/-- The off-diagonal radial numerator is linear. -/
theorem boxRadialSineNumerator_degree {d : ℕ} (i : Fin d) :
    (boxRadialSineNumerator i).totalDegree ≤ 1 := by
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])

private theorem scaledVariable_degree {d : ℕ} (c : ℂ) (i : Fin d) :
    (C c * X i).totalDegree ≤ 1 := by
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X, zero_add])

/-- The phase numerator has degree at most two for all signs and both conjugation choices. -/
theorem boxPhaseNumerator_degree {d : ℕ} (negative conjugate : Bool) (i : Fin d) :
    (boxPhaseNumerator negative conjugate i).totalDegree ≤ 2 := by
  unfold boxPhaseNumerator
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact (totalDegree_add _ _).trans (max_le (boxRadialNumerator_degree i)
    ((scaledVariable_degree _ i).trans (by decide)))

private theorem phase_real_parameter (negative : Bool) (t : ℝ) :
    unitPhase (rationalSemicircleAngle negative t) =
      (if negative then -1 else 1 : ℂ) *
        ((1 - (t : ℂ)^2 + 2 * Complex.I * (t : ℂ)) / (1 + (t : ℂ)^2)) := by
  simpa only [targetBoxAngle, targetBoxCircle_coe] using targetBoxAngle_phase negative t

/-- The polynomial phase gives its unit phase after dividing by the one used quadratic. -/
theorem boxPhaseNumerator_eval {d : ℕ} (negative conjugate : Bool) (i : Fin d) (x : Fin d → ℝ) :
    eval (Complex.ofReal ∘ x) (boxPhaseNumerator negative conjugate i) =
      (1 + (x i : ℂ)^2) *
        (if conjugate then star (unitPhase (rationalSemicircleAngle negative (x i)))
          else unitPhase (rationalSemicircleAngle negative (x i))) := by
  have h := phase_real_parameter negative (x i)
  have hden : (1 + (x i : ℂ)^2) ≠ 0 := by
    exact_mod_cast (ne_of_gt (RationalRotations.radial_denominator_pos (x i)))
  cases conjugate
  · simp only [boxPhaseNumerator, boxRadialNumerator, map_mul, eval_C, map_add, map_sub,
      map_one, map_pow, eval_X, Function.comp_apply, Bool.false_eq_true, ite_false, h]
    field_simp [hden]
  · have hc := congrArg (starRingEnd ℂ) h
    cases negative <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, map_mul, map_div₀, map_add, map_sub,
        map_neg, map_one, map_pow, map_ofNat, Complex.conj_ofReal, Complex.conj_I] at hc <;>
      simp only [boxPhaseNumerator, boxRadialNumerator, map_mul, eval_C, map_add, map_sub,
        map_one, map_pow, eval_X, Function.comp_apply, Bool.false_eq_true, ite_false, ite_true,
        Complex.star_def, hc] <;>
      field_simp [hden]

end Sandwich
