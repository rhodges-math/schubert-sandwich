import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue

/-! # Signs on the two sides of a simple polynomial root -/

namespace PolynomialSystems

open Filter Polynomial Set
open scoped Topology

noncomputable section

/-- Encode the three signs of a real value as an optional Boolean. -/
def evaluationSign (x : ℝ) : Option Bool :=
  if x = 0 then none else some (decide (0 < x))

private theorem evaluationSign_neg {x : ℝ} (hx : x < 0) :
    evaluationSign x = some false := by
  simp [evaluationSign, hx.ne, hx.not_gt]

private theorem evaluationSign_pos {x : ℝ} (hx : 0 < x) :
    evaluationSign x = some true := by
  simp [evaluationSign, hx.ne', hx]

/-- The incomplete Boolean sign records none exactly at zero. -/
theorem evaluationSign_eq_none_iff (x : ℝ) : evaluationSign x = none ↔ x = 0 := by
  by_cases h : x = 0 <;> simp [evaluationSign, h]

/-- Negation flips each nonzero sign. -/
theorem evaluationSign_negate (x : ℝ) : evaluationSign (-x) = (evaluationSign x).map Bool.not := by
  by_cases h : x = 0
  · simp [evaluationSign, h]
  rcases lt_or_gt_of_ne h with hneg | hpos
  · simp only [evaluationSign_neg hneg, evaluationSign_pos (neg_pos.mpr hneg),
      Option.map_some, Bool.not_false]
  · simp only [evaluationSign_pos hpos, evaluationSign_neg (neg_neg_of_pos hpos),
      Option.map_some, Bool.not_true]

/-- A polynomial keeps its sign locally around a point where it is nonzero. -/
theorem eventually_polynomial_sign {p : Polynomial ℝ} {x : ℝ} (h : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, evaluationSign (p.eval y) = evaluationSign (p.eval x) := by
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have he : ∀ᶠ y in 𝓝 x, p.eval y < 0 :=
      (isOpen_lt p.continuous continuous_const).mem_nhds hneg
    filter_upwards [he] with y hy
    rw [evaluationSign_neg hy, evaluationSign_neg hneg]
  · have he : ∀ᶠ y in 𝓝 x, 0 < p.eval y :=
      (isOpen_lt continuous_const p.continuous).mem_nhds hpos
    filter_upwards [he] with y hy
    rw [evaluationSign_pos hy, evaluationSign_pos hpos]

/-- On each side of a simple root the sign is determined by the derivative. -/
theorem eventually_simpleRoot_sign {p : Polynomial ℝ} {x : ℝ}
    (hroot : p.IsRoot x) (hderivative : p.derivative.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x,
      (y < x → evaluationSign (p.eval y) = some (decide (p.derivative.eval x < 0))) ∧
      (x < y → evaluationSign (p.eval y) = some (decide (0 < p.derivative.eval x))) := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  have hder : p.derivative.eval x = q.eval x := by
    rw [hq]
    simp [derivative_mul]
  have heval (y : ℝ) : p.eval y = (y - x) * q.eval y := by
    rw [hq]
    simp
  rw [hder] at hderivative ⊢
  rcases lt_or_gt_of_ne hderivative with hneg | hpos
  · have he : ∀ᶠ y in 𝓝 x, q.eval y < 0 :=
      (isOpen_lt q.continuous continuous_const).mem_nhds hneg
    filter_upwards [he] with y hy
    constructor
    · intro hlt
      have hpos_y : 0 < p.eval y := by
        rw [heval]
        exact mul_pos_of_neg_of_neg (sub_neg.mpr hlt) hy
      simp [evaluationSign_pos hpos_y, hneg]
    · intro hlt
      have hneg_y : p.eval y < 0 := by
        rw [heval]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hy
      simp [evaluationSign_neg hneg_y, hneg.not_gt]
  · have he : ∀ᶠ y in 𝓝 x, 0 < q.eval y :=
      (isOpen_lt continuous_const q.continuous).mem_nhds hpos
    filter_upwards [he] with y hy
    constructor
    · intro hlt
      have hneg_y : p.eval y < 0 := by
        rw [heval]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hy
      simp [evaluationSign_neg hneg_y, hpos.not_gt]
    · intro hlt
      have hpos_y : 0 < p.eval y := by
        rw [heval]
        exact mul_pos (sub_pos.mpr hlt) hy
      simp [evaluationSign_pos hpos_y, hpos]

/-- The two endpoint signs agree on an interval free of roots. -/
theorem polynomial_sign_eq_of_root_free {p : Polynomial ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ y ∈ Icc a b, p.eval y ≠ 0) :
    evaluationSign (p.eval a) = evaluationSign (p.eval b) := by
  rcases lt_or_gt_of_ne (h a (left_mem_Icc.mpr hab)) with ha | ha <;>
    rcases lt_or_gt_of_ne (h b (right_mem_Icc.mpr hab)) with hb | hb
  · rw [evaluationSign_neg ha, evaluationSign_neg hb]
  · have hz : 0 ∈ p.eval '' Icc a b :=
      intermediate_value_Icc hab p.continuous.continuousOn ⟨ha.le, hb.le⟩
    obtain ⟨y, hy, e⟩ := hz
    exact (h y hy e).elim
  · have hz : 0 ∈ p.eval '' Icc a b :=
      intermediate_value_Icc' hab p.continuous.continuousOn ⟨hb.le, ha.le⟩
    obtain ⟨y, hy, e⟩ := hz
    exact (h y hy e).elim
  · rw [evaluationSign_pos ha, evaluationSign_pos hb]

end

end PolynomialSystems
