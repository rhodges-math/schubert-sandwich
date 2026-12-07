import SchubertSandwich.Paper.ConditionalTargetCharts

/-! # Signed stereographic coordinate identities -/

noncomputable section

namespace Sandwich

private theorem rationalSemicircle_right {x y : ℝ} (hx : 0 ≤ x) (h : x ^ 2 + y ^ 2 = 1) :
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
    linear_combination -(y) * h

/-- The two rational semicircles cover all points of the unit circle. -/
theorem rationalSemicircle_cover (x y : ℝ) (h : x ^ 2 + y ^ 2 = 1) :
    ∃ (negative : Bool), ∃ t ∈ Set.Icc (-1 : ℝ) 1, rationalSemicircle negative t = (x, y) := by
  by_cases hx : 0 ≤ x
  · exact ⟨false, rationalSemicircle_right hx h⟩
  · have hneg : (-x) ^ 2 + (-y) ^ 2 = 1 := by simpa using h
    obtain ⟨t, ht, hv⟩ := rationalSemicircle_right (neg_nonneg.mpr (le_of_not_ge hx)) hneg
    refine ⟨true, t, ht, ?_⟩
    have he := congrArg (fun z : ℝ × ℝ => (-z.1, -z.2)) hv
    simpa [rationalSemicircle] using he

private theorem semicircleDoubleAngle (x : ℝ) :
    rationalSemicircle false x =
      (Real.cos (2 * Real.arctan x), Real.sin (2 * Real.arctan x)) := by
  have hp : 0 < 1 + x ^ 2 := by positivity
  have hs := Real.sq_sqrt hp.le
  simp only [rationalSemicircle, Bool.false_eq_true, ite_false, one_mul, Prod.mk.injEq,
    Real.cos_two_mul, Real.sin_two_mul, Real.cos_arctan, Real.sin_arctan]
  constructor
  · field_simp
    rw [hs]
    ring
  · field_simp
    rw [hs]

/-- The rational parameter and its smooth angular expression give the same point. -/
theorem rationalSemicircle_angle (negative : Bool) (x : ℝ) :
    let angle := rationalSemicircleAngle negative x
    rationalSemicircle negative x = (Real.cos (2 * Real.pi * angle),
      Real.sin (2 * Real.pi * angle)) := by
  dsimp only
  have hp := Real.pi_pos.ne'
  cases negative
  · rw [show 2 * Real.pi * rationalSemicircleAngle false x = 2 * Real.arctan x by
      simp only [rationalSemicircleAngle, Bool.false_eq_true, ite_false, add_zero]
      field_simp]
    exact semicircleDoubleAngle x
  · rw [show 2 * Real.pi * rationalSemicircleAngle true x = 2 * Real.arctan x + Real.pi by
      simp only [rationalSemicircleAngle, ite_true]
      field_simp]
    have h := congrArg (fun z : ℝ × ℝ => (-z.1, -z.2)) (semicircleDoubleAngle x)
    simpa [rationalSemicircle, Real.cos_add_pi, Real.sin_add_pi] using h

/-- A normalized turn changes with derivative at most one in a semicircle chart. -/
theorem rationalSemicircleAngle_bound (negative : Bool) (x : ℝ) :
    |deriv (rationalSemicircleAngle negative) x| = 1 / (Real.pi * (1 + x ^ 2)) ∧
      1 / (Real.pi * (1 + x ^ 2)) ≤ 1 := by
  have h := (((Real.hasDerivAt_arctan x).div_const Real.pi).add_const
    (if negative then 1 / 2 else 0)).deriv
  have hprod : 0 < Real.pi * (1 + x ^ 2) := by positivity
  have hnonneg : 0 ≤ 1 / (1 + x ^ 2) / Real.pi := by positivity
  refine ⟨?_, ?_⟩
  · change |deriv (fun x => Real.arctan x / Real.pi + _) x| = _
    rw [h, abs_of_nonneg hnonneg, div_div, mul_comm]
  · apply (div_le_iff₀ hprod).2
    have hπ := Real.one_le_pi_div_two
    nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg x)]

end Sandwich
