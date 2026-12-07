import SchubertSandwich.Paper.SamplingGrids

/-! # Geometry and rational encoding of the source grid

Closed source cubes cover the unit cube, their interiors are disjoint, and every center has
the common denominator used by the certified evaluator.
-/

namespace Sandwich

open Set Metric

/-- The number of source cubes along one coordinate times their side is one. -/
theorem source_grid_side (n s : ℕ) :
    ((2 ^ sourcePrecision n s : ℕ) : ℝ) * sourceMesh n s = 1 := by
  rw [sourceMesh_cast]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- Each closed source cube stays inside the canonical unit parameter cube. -/
theorem source_closedBall_subset_unitCube (n s : ℕ) (index : SourceIndex n s) :
    closedBall (fun i => (sourceCenter n s index i : ℝ)) ((sourceMesh n s : ℝ) / 2) ⊆
      Icc 0 1 := by
  intro x hx
  have hmesh : (0 : ℝ) < sourceMesh n s := by exact_mod_cast sourceMesh_pos n s
  rw [sourceCenter_cast] at hx
  have hgrid := CubeCovers.closed_grid_cube_bounds 0 hmesh.le index hx
  have hbounds (i : Fin (coordinateDimension n)) : 0 ≤ x i ∧ x i ≤ 1 := by
    simpa only [Pi.zero_apply, zero_add, source_grid_side] using hgrid i
  exact ⟨fun i => (hbounds i).1, fun i => (hbounds i).2⟩

/-- A strictly interior point of a source cube has every lifted coordinate
strictly between zero and one. -/
theorem source_ball_coordinates_strict {n s : ℕ} (index : SourceIndex n s)
    {x : Fin (coordinateDimension n) → ℝ}
    (hx : x ∈ ball (fun i => (sourceCenter n s index i : ℝ)) ((sourceMesh n s : ℝ) / 2)) :
    ∀ i, 0 < x i ∧ x i < 1 := by
  rw [sourceCenter_cast] at hx
  have hh : (0 : ℝ) < sourceMesh n s := by exact_mod_cast sourceMesh_pos n s
  intro i
  have hi := (norm_le_pi_norm _ i).trans_lt (mem_ball_iff_norm.mp hx)
  rw [Real.norm_eq_abs, abs_lt] at hi
  have hnonneg : 0 ≤ (((index i).val : ℕ) : ℝ) * (sourceMesh n s : ℝ) := by
    exact mul_nonneg (Nat.cast_nonneg _) hh.le
  have htop : ((index i).val : ℝ) + 1 ≤ (2 ^ sourcePrecision n s : ℕ) := by
    exact_mod_cast (index i).isLt
  have hupper := mul_le_mul_of_nonneg_right htop hh.le
  rw [source_grid_side] at hupper
  dsimp only [Pi.sub_apply, CubeCovers.gridCenter, Pi.zero_apply, zero_add] at hi
  simp only [Int.cast_natCast] at hi
  constructor <;> nlinarith [hi.1, hi.2]

/-- Every point of the unit source belongs to a closed source-grid cube. -/
theorem exists_source_closedBall (n s : ℕ) {x : Fin (coordinateDimension n) → ℝ}
    (hx : x ∈ Icc 0 1) :
    ∃ index : SourceIndex n s,
      x ∈ closedBall (fun i => (sourceCenter n s index i : ℝ))
        ((sourceMesh n s : ℝ) / 2) := by
  have hmesh : (0 : ℝ) < sourceMesh n s := by exact_mod_cast sourceMesh_pos n s
  have hbox : ∀ i, (0 : Fin (coordinateDimension n) → ℝ) i ≤ x i ∧
      x i ≤ (0 : Fin (coordinateDimension n) → ℝ) i +
        ((2 ^ sourcePrecision n s : ℕ) : ℝ) * sourceMesh n s := by
    intro i
    simpa only [Pi.zero_apply, Pi.one_apply, zero_add, source_grid_side] using
      And.intro (hx.1 i) (hx.2 i)
  obtain ⟨index, hindex⟩ := CubeCovers.exists_mem_closed_grid_cube
    (m := 2 ^ sourcePrecision n s) (0 : Fin (coordinateDimension n) → ℝ) x
    (h := (sourceMesh n s : ℝ)) hmesh (by positivity) hbox
  exact ⟨index, by simpa only [sourceCenter_cast] using hindex⟩

/-- Distinct source cubes have disjoint interiors. -/
theorem source_balls_disjoint (n s : ℕ) {index other : SourceIndex n s}
    (hne : index ≠ other) :
    Disjoint (ball (fun i => (sourceCenter n s index i : ℝ)) ((sourceMesh n s : ℝ) / 2))
      (ball (fun i => (sourceCenter n s other i : ℝ)) ((sourceMesh n s : ℝ) / 2)) := by
  rw [sourceCenter_cast, sourceCenter_cast]
  exact CubeCovers.grid_balls_disjoint (by exact_mod_cast (sourceMesh_pos n s).le)
    (fun h => hne (CubeCovers.fin_grid_index_injective h))

/-- The source center has one common power-of-two denominator and an odd numerator. -/
theorem sourceCenter_eq_fraction (n s : ℕ) (index : SourceIndex n s)
    (i : Fin (coordinateDimension n)) :
    sourceCenter n s index i = (2 * ((index i).val : ℚ) + 1) /
      (2 : ℚ) ^ (sourcePrecision n s + 1) := by
  simp only [sourceCenter, dyadicCubeCenter, pow_succ]
  field_simp

end Sandwich
