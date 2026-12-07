import SchubertSandwich.Paper.DyadicCubeSets

/-! # Source-grid geometry on a dyadic mesh -/

namespace Sandwich

open Set Metric

/-- The rational side remains positive in the real coordinate space. -/
theorem dyadicCubeSide_pos (p : ℕ) : 0 < dyadicCubeSide p := by
  unfold dyadicCubeSide
  positivity

/-- The rational side has the same dyadic expression after casting. -/
theorem dyadicCubeSide_cast (p : ℕ) : (dyadicCubeSide p : ℝ) = ((2 : ℝ) ^ p)⁻¹ := by
  simp [dyadicCubeSide]

/-- The real center agrees with the ordinary coordinate grid. -/
theorem dyadicCubeCenter_cast (n p : ℕ) (index : CubeIndex n p) :
    (fun i => (dyadicCubeCenter n p index i : ℝ)) =
      CubeCovers.gridCenter 0 (dyadicCubeSide p) (fun i => (index i).val) := by
  ext i
  simp [dyadicCubeCenter, dyadicCubeSide, CubeCovers.gridCenter]

/-- The number of source cubes along one coordinate times their side is one. -/
theorem dyadic_grid_side (p : ℕ) :
    ((2 ^ p : ℕ) : ℝ) * dyadicCubeSide p = 1 := by
  rw [dyadicCubeSide_cast]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- Each closed source cube stays inside the canonical unit parameter cube. -/
theorem dyadic_closedBall_subset_unitCube (n p : ℕ) (index : CubeIndex n p) :
    closedBall (fun i => (dyadicCubeCenter n p index i : ℝ)) ((dyadicCubeSide p : ℝ) / 2) ⊆
      Icc 0 1 := by
  intro x hx
  have hmesh : (0 : ℝ) < dyadicCubeSide p := by exact_mod_cast dyadicCubeSide_pos p
  rw [dyadicCubeCenter_cast] at hx
  have hgrid := CubeCovers.closed_grid_cube_bounds 0 hmesh.le index hx
  have hbounds (i : Fin (coordinateDimension n)) : 0 ≤ x i ∧ x i ≤ 1 := by
    simpa only [Pi.zero_apply, zero_add, dyadic_grid_side] using hgrid i
  exact ⟨fun i => (hbounds i).1, fun i => (hbounds i).2⟩

/-- A strictly interior point of a source cube has every lifted coordinate
strictly between zero and one. -/
theorem dyadic_ball_coordinates_strict {n p : ℕ} (index : CubeIndex n p)
    {x : Fin (coordinateDimension n) → ℝ}
    (hx : x ∈ ball (fun i => (dyadicCubeCenter n p index i : ℝ)) ((dyadicCubeSide p : ℝ) / 2)) :
    ∀ i, 0 < x i ∧ x i < 1 := by
  rw [dyadicCubeCenter_cast] at hx
  have hh : (0 : ℝ) < dyadicCubeSide p := by exact_mod_cast dyadicCubeSide_pos p
  intro i
  have hi := (norm_le_pi_norm _ i).trans_lt (mem_ball_iff_norm.mp hx)
  rw [Real.norm_eq_abs, abs_lt] at hi
  have hnonneg : 0 ≤ (((index i).val : ℕ) : ℝ) * (dyadicCubeSide p : ℝ) := by
    exact mul_nonneg (Nat.cast_nonneg _) hh.le
  have htop : ((index i).val : ℝ) + 1 ≤ (2 ^ p : ℕ) := by
    exact_mod_cast (index i).isLt
  have hupper := mul_le_mul_of_nonneg_right htop hh.le
  rw [dyadic_grid_side] at hupper
  dsimp only [Pi.sub_apply, CubeCovers.gridCenter, Pi.zero_apply, zero_add] at hi
  simp only [Int.cast_natCast] at hi
  constructor <;> nlinarith [hi.1, hi.2]

/-- Every point of the unit source belongs to a closed source-grid cube. -/
theorem exists_dyadic_closedBall (n p : ℕ) {x : Fin (coordinateDimension n) → ℝ}
    (hx : x ∈ Icc 0 1) :
    ∃ index : CubeIndex n p,
      x ∈ closedBall (fun i => (dyadicCubeCenter n p index i : ℝ))
        ((dyadicCubeSide p : ℝ) / 2) := by
  have hmesh : (0 : ℝ) < dyadicCubeSide p := by exact_mod_cast dyadicCubeSide_pos p
  have hbox : ∀ i, (0 : Fin (coordinateDimension n) → ℝ) i ≤ x i ∧
      x i ≤ (0 : Fin (coordinateDimension n) → ℝ) i +
        ((2 ^ p : ℕ) : ℝ) * dyadicCubeSide p := by
    intro i
    simpa only [Pi.zero_apply, Pi.one_apply, zero_add, dyadic_grid_side] using
      And.intro (hx.1 i) (hx.2 i)
  obtain ⟨index, hindex⟩ := CubeCovers.exists_mem_closed_grid_cube
    (m := 2 ^ p) (0 : Fin (coordinateDimension n) → ℝ) x
    (h := (dyadicCubeSide p : ℝ)) hmesh (by positivity) hbox
  exact ⟨index, by simpa only [dyadicCubeCenter_cast] using hindex⟩

/-- Distinct source cubes have disjoint interiors. -/
theorem dyadic_balls_disjoint (n p : ℕ) {index other : CubeIndex n p}
    (hne : index ≠ other) :
    Disjoint (ball (fun i => (dyadicCubeCenter n p index i : ℝ)) ((dyadicCubeSide p : ℝ) / 2))
      (ball (fun i => (dyadicCubeCenter n p other i : ℝ)) ((dyadicCubeSide p : ℝ) / 2)) := by
  rw [dyadicCubeCenter_cast, dyadicCubeCenter_cast]
  exact CubeCovers.grid_balls_disjoint (by exact_mod_cast (dyadicCubeSide_pos p).le)
    (fun h => hne (CubeCovers.fin_grid_index_injective h))

end Sandwich
