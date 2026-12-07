import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Algebra.Order.Field
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedPolynomialIVT

/-! # Signs on the two sides of a simple polynomial root -/

namespace PolynomialSystems

open Filter Polynomial Set
open scoped Topology

noncomputable section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Encode the three signs of an ordered field value as an optional Boolean. -/
def orderedEvaluationSign (x : K) : Option Bool :=
  if x = 0 then none else some (decide (0 < x))

omit [IsStrictOrderedRing K] in
/-- A negative field element is encoded by `some false`. -/
theorem orderedEvaluationSign_neg {x : K} (hx : x < 0) :
    orderedEvaluationSign x = some false := by
  simp [orderedEvaluationSign, hx.ne, hx.not_gt]

omit [IsStrictOrderedRing K] in
/-- A positive field element is encoded by `some true`. -/
theorem orderedEvaluationSign_pos {x : K} (hx : 0 < x) :
    orderedEvaluationSign x = some true := by
  simp [orderedEvaluationSign, hx.ne', hx]

omit [IsStrictOrderedRing K] in
/-- The optional Boolean sign records `none` exactly at zero. -/
theorem orderedEvaluationSign_eq_none_iff (x : K) : orderedEvaluationSign x = none ↔ x = 0 := by
  by_cases h : x = 0 <;> simp [orderedEvaluationSign, h]

/-- Negation flips each nonzero sign. -/
theorem orderedEvaluationSign_negate (x : K) : orderedEvaluationSign (-x) =
    (orderedEvaluationSign x).map Bool.not := by
  by_cases h : x = 0
  · simp [orderedEvaluationSign, h]
  rcases lt_or_gt_of_ne h with hneg | hpos
  · simp only [orderedEvaluationSign_neg hneg, orderedEvaluationSign_pos (neg_pos.mpr hneg),
      Option.map_some, Bool.not_false]
  · simp only [orderedEvaluationSign_pos hpos, orderedEvaluationSign_neg (neg_neg_of_pos hpos),
      Option.map_some, Bool.not_true]

variable [TopologicalSpace K] [OrderTopology K]

/-- A polynomial keeps its sign locally around a point where it is nonzero. -/
theorem eventually_ordered_polynomial_sign {p : Polynomial K} {x : K} (h : p.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x, orderedEvaluationSign (p.eval y) = orderedEvaluationSign (p.eval x) := by
  rcases lt_or_gt_of_ne h with hneg | hpos
  · have he : ∀ᶠ y in 𝓝 x, p.eval y < 0 :=
      (isOpen_lt p.continuous continuous_const).mem_nhds hneg
    filter_upwards [he] with y hy
    rw [orderedEvaluationSign_neg hy, orderedEvaluationSign_neg hneg]
  · have he : ∀ᶠ y in 𝓝 x, 0 < p.eval y :=
      (isOpen_lt continuous_const p.continuous).mem_nhds hpos
    filter_upwards [he] with y hy
    rw [orderedEvaluationSign_pos hy, orderedEvaluationSign_pos hpos]

/-- On each side of a simple root the sign is determined by the derivative. -/
theorem eventually_ordered_simpleRoot_sign {p : Polynomial K} {x : K}
    (hroot : p.IsRoot x) (hderivative : p.derivative.eval x ≠ 0) :
    ∀ᶠ y in 𝓝 x,
      (y < x → orderedEvaluationSign (p.eval y) = some (decide (p.derivative.eval x < 0))) ∧
      (x < y → orderedEvaluationSign (p.eval y) = some (decide (0 < p.derivative.eval x))) := by
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hroot
  have hder : p.derivative.eval x = q.eval x := by
    rw [hq]
    simp [derivative_mul]
  have heval (y : K) : p.eval y = (y - x) * q.eval y := by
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
      simp [orderedEvaluationSign_pos hpos_y, hneg]
    · intro hlt
      have hneg_y : p.eval y < 0 := by
        rw [heval]
        exact mul_neg_of_pos_of_neg (sub_pos.mpr hlt) hy
      simp [orderedEvaluationSign_neg hneg_y, hneg.not_gt]
  · have he : ∀ᶠ y in 𝓝 x, 0 < q.eval y :=
      (isOpen_lt continuous_const q.continuous).mem_nhds hpos
    filter_upwards [he] with y hy
    constructor
    · intro hlt
      have hneg_y : p.eval y < 0 := by
        rw [heval]
        exact mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hy
      simp [orderedEvaluationSign_neg hneg_y, hpos.not_gt]
    · intro hlt
      have hpos_y : 0 < p.eval y := by
        rw [heval]
        exact mul_pos (sub_pos.mpr hlt) hy
      simp [orderedEvaluationSign_pos hpos_y, hpos]

end

end PolynomialSystems
