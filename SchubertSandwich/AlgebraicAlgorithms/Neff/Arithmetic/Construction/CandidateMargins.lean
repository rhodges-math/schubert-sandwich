
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # A margin for rounding a balanced splitting candidate -/

namespace PolynomialSystems

/-- The quotient root or one of the two symmetric translations is inside the base
when the base is wider than the translation and the quotient root is inside the enlarged
interval. -/
theorem shifted_candidate_in_base {left right point offset : ℝ}
    (hwidth : offset < right - left)
    (hleft : left - offset < point) (hright : point < right + offset) :
    ∃ candidate ∈ [point, point + offset, point - offset], left < candidate ∧ candidate <
      right := by
  by_cases hl : point ≤ left
  · exact ⟨point + offset, by simp, by linarith, by linarith⟩
  by_cases hr : right ≤ point
  · exact ⟨point - offset, by simp, by linarith, by linarith⟩
  exact ⟨point, by simp, lt_of_not_ge hl, lt_of_not_ge hr⟩

/-- Clipping preserves a base candidate, and a clip endpoint is used only when
the candidate lay outside the original width bound. -/
theorem clipped_candidate_in_base {left right cap point : ℝ}
    (hcap : 0 ≤ cap) (ha : left ≤ cap) (hb : -cap ≤ right)
    (hl : left ≤ point) (hr : point ≤ right) :
    max left (-cap) ≤ min cap (max (-cap) point) ∧
      min cap (max (-cap) point) ≤ min right cap := by
  constructor
  · apply le_min
    · exact max_le ha (by linarith)
    · exact max_le (hl.trans (le_max_right _ _)) (le_max_left _ _)
  · apply le_min
    · exact (min_le_right _ _).trans (max_le hb hr)
    · exact min_le_left _ _

/-- If the original base contains a coordinate inside the smaller radius, the
base clipped at the larger radius still spans the required number of cells. -/
theorem clipped_base_width {left right radius cap coordinate cell : ℝ}
    (hcell : 0 ≤ cell) (hr : 0 ≤ radius) (hslack : 8 * cell ≤ cap - radius)
    (hwidth : 8 * cell ≤ right - left)
    (ha : left ≤ coordinate) (hb : coordinate ≤ right)
    (hcoord : |coordinate| ≤ radius) :
    8 * cell ≤ min right cap - max left (-cap) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hcoord
  rw [le_sub_iff_add_le]
  apply le_min
  · rw [add_max]
    exact max_le (by linarith) (by linarith)
  · rw [add_max]
    exact max_le (by linarith) (by linarith)

/-- The grid points centered at the floor of a candidate. -/
noncomputable def neighboringGridPoints (cell point : ℝ) : List ℝ :=
  let index : ℤ := ⌊point / cell⌋
  [index - 2, index - 1, index, index + 1, index + 2].map fun k : ℤ => (k : ℝ) * cell

/-- Rounding produces an integer multiple of the requested cell width. -/
theorem neighboringGridPoints_lattice (cell point : ℝ) {r : ℝ}
    (hr : r ∈ neighboringGridPoints cell point) : ∃ k : ℤ, r = (k : ℝ) * cell := by
  obtain ⟨k, _, hk⟩ := List.mem_map.mp hr
  exact ⟨k, hk.symm⟩

/-- A neighboring grid point has an interior margin of one cell, allowing the
subsequent root-clearance move in either direction. -/
theorem neighboringGridPoints_maintain_interior {left right cell point : ℝ}
    (hcell : 0 < cell) (hwidth : 8 * cell ≤ right - left)
    (hleft : left ≤ point) (hright : point ≤ right) :
    ∃ rounded ∈ neighboringGridPoints cell point,
      ∀ moved, |moved - rounded| ≤ cell → left < moved ∧ moved < right := by
  let index : ℤ := ⌊point / cell⌋
  have h₀ : ((index : ℤ) : ℝ) * cell ≤ point := (le_div_iff₀ hcell).mp (Int.floor_le _)
  have h₁ : point < ((index : ℝ) + 1) * cell := (div_lt_iff₀ hcell).mp (Int.lt_floor_add_one _)
  by_cases hmid : point ≤ (left + right) / 2
  · let candidate := ((index + 2 : ℤ) : ℝ) * cell
    have hC : candidate = (index : ℝ) * cell + 2 * cell := by
      dsimp [candidate]
      norm_num
      ring
    refine ⟨candidate, ?_, ?_⟩
    · simp [candidate, index, neighboringGridPoints]
    · intro moved hmove
      obtain ⟨hlo, hhi⟩ := abs_le.mp hmove
      constructor <;> linarith
  · let candidate := ((index - 2 : ℤ) : ℝ) * cell
    have hC : candidate = (index : ℝ) * cell - 2 * cell := by
      dsimp [candidate]
      norm_num
      ring
    refine ⟨candidate, ?_, ?_⟩
    · simp [candidate, index, neighboringGridPoints]
    · intro moved hmove
      obtain ⟨hlo, hhi⟩ := abs_le.mp hmove
      have hm : (left + right) / 2 < point := lt_of_not_ge hmid
      constructor <;> linarith

end PolynomialSystems
