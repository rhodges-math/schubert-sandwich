import SchubertSandwich.Paper.ConditionalTargetSemicircles
import SchubertSandwich.CompactIncidence.SourceAngleSeams
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Angle charts for the unit circle -/

noncomputable section

namespace Sandwich

open CompactIncidence

/-- A signed semicircle angle in normalized turns modulo one. -/
def targetBoxAngle (negative : Bool) (x : ℝ) : UnitAddCircle :=
  (rationalSemicircleAngle negative x : ℝ)

/-- The two branches use the same arctangent with a half-turn offset. -/
theorem targetBoxAngle_formulas (x : ℝ) :
    targetBoxAngle false x = ((Real.arctan x / Real.pi : ℝ) : UnitAddCircle) ∧
    targetBoxAngle true x = ((Real.arctan x / Real.pi + 1 / 2 : ℝ) : UnitAddCircle) := by
  simp [targetBoxAngle, rationalSemicircleAngle]

/-- The real lift of either semicircle angle has the indicated positive slope. -/
theorem targetBoxAngle_lift_derivative (negative : Bool) (x : ℝ) :
    deriv (rationalSemicircleAngle negative) x = 1 / (Real.pi * (1 + x ^ 2)) ∧
      0 < 1 / (Real.pi * (1 + x ^ 2)) ∧ 1 / (Real.pi * (1 + x ^ 2)) ≤ 1 := by
  have h := (((Real.hasDerivAt_arctan x).div_const Real.pi).add_const
    (if negative then 1 / 2 else 0)).deriv
  refine ⟨?_, by positivity, (rationalSemicircleAngle_bound negative x).2⟩
  change deriv (fun x => Real.arctan x / Real.pi + _) x = _
  rw [h, div_div, mul_comm]

/-- The complex circle map sends a normalized turn to its unit complex phase. -/
theorem targetBoxCircle_coe (x : ℝ) :
    (AddCircle.toCircle (x : UnitAddCircle) : ℂ) = unitPhase x := by
  rw [AddCircle.toCircle_apply_mk, div_one]
  rfl

private theorem targetBoxAngle_pair (negative : Bool) (x : ℝ) :
    ((AddCircle.toCircle (targetBoxAngle negative x) : ℂ).re,
      (AddCircle.toCircle (targetBoxAngle negative x) : ℂ).im) =
        rationalSemicircle negative x := by
  rw [targetBoxAngle, targetBoxCircle_coe, unitPhase_re, unitPhase_im]
  exact (rationalSemicircle_angle negative x).symm

/-- The unit complex phase expressed by the rational semicircle chart. -/
theorem targetBoxAngle_phase (negative : Bool) (x : ℝ) :
    (AddCircle.toCircle (targetBoxAngle negative x) : ℂ) =
      (if negative then -1 else 1 : ℂ) *
        ((1 - (x : ℂ)^2 + 2 * Complex.I * (x : ℂ)) / (1 + (x : ℂ)^2)) := by
  let phase := (AddCircle.toCircle (targetBoxAngle negative x) : ℂ)
  have he : phase = ((rationalSemicircle negative x).1 : ℂ) +
      ((rationalSemicircle negative x).2 : ℂ) * Complex.I := by
    apply Complex.ext
    · simpa [phase] using congrArg Prod.fst (targetBoxAngle_pair negative x)
    · simpa [phase] using congrArg Prod.snd (targetBoxAngle_pair negative x)
  change phase = _
  rw [he]
  cases negative <;> simp only [rationalSemicircle, Bool.false_eq_true, ite_false, ite_true,
    one_mul, neg_one_mul] <;> push_cast <;> ring

private theorem targetBoxAngle_right {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, rationalSemicircle false t = (x, y) := by
  have hp : 0 < 1 + x := by linarith
  have hy₀ : -1 ≤ y := by nlinarith [sq_nonneg x, sq_nonneg (y + 1)]
  have hy₁ : y ≤ 1 := by nlinarith [sq_nonneg x, sq_nonneg (y - 1)]
  refine ⟨y / (1 + x), ⟨(le_div_iff₀ hp).2 (by linarith),
    (div_le_iff₀ hp).2 (by linarith)⟩, ?_⟩
  have hden : 0 < 1 + (y / (1 + x)) ^ 2 := by positivity
  simp only [rationalSemicircle, Bool.false_eq_true, ite_false, one_mul, Prod.mk.injEq]
  rw [div_eq_iff hden.ne', div_eq_iff hden.ne']
  constructor
  · field_simp
    linear_combination -(x + 1) * h
  · field_simp
    linear_combination -y * h

private theorem targetBoxAngle_chartPair (negative : Bool) {x y : ℝ}
    (hx : if negative then x ≤ 0 else 0 ≤ x) (h : x ^ 2 + y ^ 2 = 1) :
    ∃ t ∈ Set.Icc (-1 : ℝ) 1, rationalSemicircle negative t = (x, y) := by
  cases negative
  · exact targetBoxAngle_right hx h
  · have hneg : (-x) ^ 2 + (-y) ^ 2 = 1 := by simpa using h
    obtain ⟨t, ht, hv⟩ := targetBoxAngle_right (neg_nonneg.mpr hx) hneg
    refine ⟨t, ht, ?_⟩
    have he := congrArg (fun z : ℝ × ℝ => (-z.1, -z.2)) hv
    simpa [rationalSemicircle] using he

/-- Each branch maps the closed interval onto its corresponding closed semicircle. -/
theorem targetBoxAngle_image (negative : Bool) (θ : UnitAddCircle) :
    θ ∈ targetBoxAngle negative '' Set.Icc (-1 : ℝ) 1 ↔
      if negative then (AddCircle.toCircle θ : ℂ).re ≤ 0 else
        0 ≤ (AddCircle.toCircle θ : ℂ).re := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h := congrArg Prod.fst (targetBoxAngle_pair negative x)
    have hx₂ : 0 ≤ 1 - x ^ 2 := by
      have hm := mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 1 + x by linarith [hx.1])
      nlinarith
    have hp : 0 ≤ (1 - x ^ 2) / (1 + x ^ 2) := div_nonneg hx₂ (by positivity)
    change (AddCircle.toCircle (targetBoxAngle negative x) : ℂ).re = _ at h
    rw [h]
    cases negative <;> simpa [rationalSemicircle] using hp
  · intro hx
    let z := (AddCircle.toCircle θ : ℂ)
    have hz : z = unitPhase (normalizedAngle θ) := by
      rw [← targetBoxCircle_coe, circle_normalizedAngle]
    have hsq : z.re ^ 2 + z.im ^ 2 = 1 := by
      rw [hz, unitPhase_re, unitPhase_im, add_comm, Real.sin_sq_add_cos_sq]
    obtain ⟨t, ht, hpair⟩ := targetBoxAngle_chartPair negative hx hsq
    refine ⟨t, ht, AddCircle.injective_toCircle one_ne_zero ?_⟩
    apply Subtype.ext
    apply Complex.ext
    · exact congrArg Prod.fst ((targetBoxAngle_pair negative t).trans hpair)
    · exact congrArg Prod.snd ((targetBoxAngle_pair negative t).trans hpair)

/-- The two angle charts cover the full circle. -/
theorem targetBoxAngle_cover (θ : UnitAddCircle) :
    ∃ (negative : Bool), ∃ x ∈ Set.Icc (-1 : ℝ) 1, targetBoxAngle negative x = θ := by
  by_cases h : 0 ≤ (AddCircle.toCircle θ : ℂ).re
  · exact ⟨false, (targetBoxAngle_image false θ).mpr h⟩
  · exact ⟨true, (targetBoxAngle_image true θ).mpr (le_of_not_ge h)⟩

end Sandwich
