import SchubertSandwich.DyadicEvaluation.Trigonometric

/-!
# Error propagation under angle doubling

The sine and cosine double-angle formulas use rational arithmetic. When both incoming errors
are at most one, one doubling increases the common error bound by a factor of at most six.
-/

namespace DyadicEvaluation

/-- An approximation within one of a number bounded by one is bounded by two. -/
theorem abs_le_two_of_error {a b ε : ℝ} (hab : |a - b| ≤ ε) (hb : |b| ≤ 1)
    (hε : ε ≤ 1) : |a| ≤ 2 := by
  calc
    |a| = |(a - b) + b| := by congr 1; ring
    _ ≤ |a - b| + |b| := abs_add_le _ _
    _ ≤ 2 := by linarith

/-- A product error is bounded by the component errors and bounds on the two other factors. -/
theorem mul_error_bound {a b c d ε M N : ℝ} (hac : |a - c| ≤ ε)
    (hbd : |b - d| ≤ ε) (hb : |b| ≤ M) (hc : |c| ≤ N)
    (hε : 0 ≤ ε) (hN : 0 ≤ N) :
    |a * b - c * d| ≤ ε * M + N * ε := by
  calc
    |a * b - c * d| = |(a - c) * b + c * (b - d)| := by congr 1; ring
    _ ≤ |(a - c) * b| + |c * (b - d)| := abs_add_le _ _
    _ = |a - c| * |b| + |c| * |b - d| := by rw [abs_mul, abs_mul]
    _ ≤ ε * M + N * ε :=
      add_le_add (mul_le_mul hac hb (abs_nonneg b) hε)
        (mul_le_mul hc hbd (abs_nonneg (b - d)) hN)

/-- Squaring an approximation to a number of absolute value at most one triples its error. -/
theorem sq_error_bound {a b ε : ℝ} (hab : |a - b| ≤ ε) (hb : |b| ≤ 1)
    (hεnonneg : 0 ≤ ε) (hε : ε ≤ 1) : |a ^ 2 - b ^ 2| ≤ 3 * ε := by
  have h := mul_error_bound hab hab (abs_le_two_of_error hab hb hε) hb
    hεnonneg (by norm_num)
  simpa only [← pow_two] using h.trans_eq (by ring)

/-- Doubling sine and cosine pairs uses only products and differences in the coefficient ring. -/
def doubleAngle {R : Type*} [Ring R] (p : R × R) : R × R :=
  (2 * p.1 * p.2, p.2 ^ 2 - p.1 ^ 2)

/-- A double-angle step multiplies a simultaneous sine and cosine error bound by at most six. -/
theorem doubleAngle_error {p : ℚ × ℚ} {x ε : ℝ}
    (hs : |(p.1 : ℝ) - Real.sin x| ≤ ε)
    (hc : |(p.2 : ℝ) - Real.cos x| ≤ ε) (hεnonneg : 0 ≤ ε) (hε : ε ≤ 1) :
    |((doubleAngle p).1 : ℝ) - Real.sin (2 * x)| ≤ 6 * ε ∧
      |((doubleAngle p).2 : ℝ) - Real.cos (2 * x)| ≤ 6 * ε := by
  have hsin := Real.abs_sin_le_one x
  have hcos := Real.abs_cos_le_one x
  constructor
  · have hprod := mul_error_bound hs hc (abs_le_two_of_error hc hcos hε) hsin
      hεnonneg (by norm_num)
    have hrewrite : ((doubleAngle p).1 : ℝ) - Real.sin (2 * x) =
        2 * ((p.1 : ℝ) * p.2 - Real.sin x * Real.cos x) := by
      simp only [doubleAngle, Rat.cast_mul, Rat.cast_ofNat, Real.sin_two_mul]
      ring
    rw [hrewrite, abs_mul]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  · have hsquare := sq_error_bound hs hsin hεnonneg hε
    have hcsquare := sq_error_bound hc hcos hεnonneg hε
    have hrewrite : ((doubleAngle p).2 : ℝ) - Real.cos (2 * x) =
        ((p.2 : ℝ) ^ 2 - (Real.cos x) ^ 2) -
          ((p.1 : ℝ) ^ 2 - (Real.sin x) ^ 2) := by
      simp only [doubleAngle, Rat.cast_sub, Rat.cast_pow, Real.cos_two_mul']
      ring
    rw [hrewrite]
    exact (abs_sub _ _).trans (add_le_add hcsquare hsquare) |>.trans_eq (by ring)

/-- Repeated double-angle steps on a sine/cosine pair in a coefficient ring. -/
def doubleAngles {R : Type*} [Ring R] : ℕ → R × R → R × R
  | 0, p => p
  | k + 1, p => doubleAngle (doubleAngles k p)

/-- Repeated doubling amplifies a simultaneous error bound by at most the corresponding power
of six, as long as that bound remains at most one. -/
theorem doubleAngles_error (k : ℕ) {p : ℚ × ℚ} {x ε : ℝ}
    (hs : |(p.1 : ℝ) - Real.sin x| ≤ ε)
    (hc : |(p.2 : ℝ) - Real.cos x| ≤ ε) (hεnonneg : 0 ≤ ε)
    (hsmall : (6 : ℝ) ^ k * ε ≤ 1) :
    |((doubleAngles k p).1 : ℝ) - Real.sin ((2 : ℝ) ^ k * x)| ≤ 6 ^ k * ε ∧
      |((doubleAngles k p).2 : ℝ) - Real.cos ((2 : ℝ) ^ k * x)| ≤ 6 ^ k * ε := by
  induction k with
  | zero => simpa only [doubleAngles, pow_zero, one_mul] using And.intro hs hc
  | succ k ih =>
    have hnonneg : 0 ≤ (6 : ℝ) ^ k * ε := mul_nonneg (by positivity) hεnonneg
    have hprevious : (6 : ℝ) ^ k * ε ≤ 1 := by
      rw [pow_succ] at hsmall
      nlinarith
    obtain ⟨hs', hc'⟩ := ih hprevious
    have hstep := doubleAngle_error hs' hc' hnonneg hprevious
    have hangle : (2 : ℝ) ^ (k + 1) * x = 2 * (2 ^ k * x) := by
      rw [pow_succ]
      ring
    simpa only [doubleAngles, hangle, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hstep

/-- A rational sine/cosine approximation on a bounded interval, obtained by four doublings. -/
def trigApprox (q : ℚ) (a : ℕ) : ℚ × ℚ :=
  doubleAngles 4 (sinApprox (q / 16) (a + 9), cosApprox (q / 16) (a + 9))

/-- The bounded-angle evaluator applies four doublings to the scaled Taylor pair. -/
theorem trigApprox_eq (q : ℚ) (a : ℕ) :
    trigApprox q a =
      doubleAngles 4 (sinApprox (q / 16) (a + 9), cosApprox (q / 16) (a + 9)) := rfl

/-- Four angle doublings leave enough geometric precision for the requested binary error. -/
theorem four_doublings_budget (a : ℕ) :
    (6 : ℝ) ^ 4 * ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (a + 9)) ≤ (1 / 2 : ℝ) ^ a := by
  calc
    (6 : ℝ) ^ 4 * ((4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (a + 9)) =
        ((6 : ℝ) ^ 4 * (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ 9) * (1 / 4 : ℝ) ^ a := by
      rw [pow_add]
      ring
    _ ≤ 1 * (1 / 2 : ℝ) ^ a :=
      mul_le_mul (by norm_num) (pow_le_pow_left₀ (by norm_num) (by norm_num) a)
        (by positivity) (by norm_num)
    _ = (1 / 2 : ℝ) ^ a := one_mul _

/-- The rational bounded-angle sine and cosine approximations have the requested binary error. -/
theorem trigApprox_error (q : ℚ) (hq : |(q : ℝ)| ≤ 8) (a : ℕ) :
    |((trigApprox q a).1 : ℝ) - Real.sin q| ≤ (1 / 2 : ℝ) ^ a ∧
      |((trigApprox q a).2 : ℝ) - Real.cos q| ≤ (1 / 2 : ℝ) ^ a := by
  have hscaled : |((q / 16 : ℚ) : ℝ)| ≤ 1 / 2 := by
    norm_num [abs_div]
    linarith
  have hbound := four_doublings_budget a
  have hunit : (1 / 2 : ℝ) ^ a ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h := doubleAngles_error 4
    (p := (sinApprox (q / 16) (a + 9), cosApprox (q / 16) (a + 9)))
    (x := ((q / 16 : ℚ) : ℝ)) (ε := (4 / 3 : ℝ) * (1 / 4 : ℝ) ^ (a + 9))
    (sinApprox_error (q / 16) hscaled (a + 9))
    (cosApprox_error (q / 16) hscaled (a + 9)) (by positivity) (hbound.trans hunit)
  have hangle : (2 : ℝ) ^ 4 * ((q / 16 : ℚ) : ℝ) = (q : ℝ) := by
    push_cast
    ring
  rw [← trigApprox_eq, hangle] at h
  exact ⟨h.1.trans hbound, h.2.trans hbound⟩

end DyadicEvaluation
