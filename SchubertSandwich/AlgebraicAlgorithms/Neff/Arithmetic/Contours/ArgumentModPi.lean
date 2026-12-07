
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! # The angle modulo π with the upper imaginary ray as the boundary value -/

namespace PolynomialSystems

open Complex

/-- Choose the representative having positive real part, or the upper point on the imaginary
axis. -/
noncomputable def rightPhaseRepresentative (z : ℂ) : ℂ :=
  if 0 < z.re ∨ (z.re = 0 ∧ 0 ≤ z.im) then z else -z

/-- The principal angle of the chosen representative modulo π. -/
noncomputable def argModPi (z : ℂ) : ℝ :=
  (rightPhaseRepresentative z).arg

/-- Moving the phase to the upper half-plane adds π exactly in the quadrants
where the real and imaginary parts have opposite signs. -/
theorem argModPi_add_opposite_quadrant (z : ℂ) (him : z.im ≠ 0) :
    argModPi z + (if 0 < z.re ∧ z.im < 0 ∨ z.re < 0 ∧ 0 < z.im then Real.pi else 0) =
      (if 0 < z.im then z else -z).arg := by
  rcases lt_or_gt_of_ne him with hneg | hpos
  · rcases lt_trichotomy z.re 0 with hre | hre | hre
    · simp [argModPi, rightPhaseRepresentative, hneg.not_gt, hneg.not_ge, hre, hre.not_gt, hre.ne]
    · simp [argModPi, rightPhaseRepresentative, hneg.not_gt, hneg.not_ge, hre]
    · simp [argModPi, rightPhaseRepresentative, hneg.not_gt, hneg, hre,
        arg_neg_eq_arg_add_pi_of_im_neg hneg]
  · rcases lt_trichotomy z.re 0 with hre | hre | hre
    · simp [argModPi, rightPhaseRepresentative, hpos, hpos.not_gt, hre, hre.not_gt, hre.ne,
        arg_neg_eq_arg_sub_pi_of_im_pos hpos]
    · simp [argModPi, rightPhaseRepresentative, hpos, hpos.le, hpos.not_gt, hre]
    · simp [argModPi, rightPhaseRepresentative, hpos, hpos.not_gt, hre, hre.le]

/-- The representative angle lies in the closed right-half-plane range. -/
theorem abs_argModPi_le_pi_div_two (z : ℂ) : |argModPi z| ≤ Real.pi / 2 := by
  unfold argModPi
  apply abs_arg_le_pi_div_two_iff.mpr
  unfold rightPhaseRepresentative
  split_ifs with h
  · exact h.elim LT.lt.le fun h' => h'.1.ge
  · simpa only [Complex.neg_re, neg_nonneg] using le_of_not_gt (fun hz => h (Or.inl hz))

/-- Doubling the argument gives the square of the unit complex number in the direction of `z`. -/
lemma exp_two_mul_arg_eq_normalized_sq (z : ℂ) (hz : z ≠ 0) :
    exp (2 * (z.arg : ℂ) * I) = (z / (‖z‖ : ℂ)) ^ 2 := by
  have hden : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hunit : exp ((z.arg : ℂ) * I) = z / (‖z‖ : ℂ) :=
    (eq_div_iff hden).mpr (by rw [mul_comm]; exact norm_mul_exp_arg_mul_I z)
  rw [← hunit, pow_two, ← exp_add]
  ring_nf

/-- Doubling the angle eliminates the sign of the representative. -/
theorem exp_two_mul_argModPi (z : ℂ) (hz : z ≠ 0) :
    exp (2 * (argModPi z : ℂ) * I) = (z / (‖z‖ : ℂ)) ^ 2 := by
  unfold argModPi rightPhaseRepresentative
  split_ifs
  · exact exp_two_mul_arg_eq_normalized_sq z hz
  · rw [exp_two_mul_arg_eq_normalized_sq (-z) (neg_ne_zero.mpr hz), norm_neg, neg_div, neg_sq]

end PolynomialSystems
