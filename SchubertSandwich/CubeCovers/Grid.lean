import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cubes in a translated lattice

Integer lattice indices determine source cube centers with disjoint interiors.
Finite closed grids cover their enclosing boxes.
-/

namespace CubeCovers

open Set Metric

/-- The center of an integer-indexed cube in a translated grid of side `h`. -/
noncomputable def gridCenter {d : ℕ} (base : Fin d → ℝ) (h : ℝ) (index : Fin d → ℤ) :
    Fin d → ℝ :=
  fun i => base i + ((index i : ℝ) + 1 / 2) * h

/-- Distinct grid centers are separated by at least the grid side in supremum norm. -/
theorem gridCenter_separation {d : ℕ} {base : Fin d → ℝ} {h : ℝ}
    {index other : Fin d → ℤ} (hh : 0 ≤ h) (hne : index ≠ other) :
    h ≤ dist (gridCenter base h index) (gridCenter base h other) := by
  obtain ⟨i, hi⟩ : ∃ i, index i ≠ other i := Function.ne_iff.mp hne
  have habs : (1 : ℝ) ≤ |(index i : ℝ) - (other i : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  have hcoordinate : h ≤ ‖(gridCenter base h index - gridCenter base h other) i‖ := by
    have heq : (gridCenter base h index - gridCenter base h other) i =
        ((index i : ℝ) - (other i : ℝ)) * h := by
      dsimp only [Pi.sub_apply, gridCenter]
      ring
    rw [heq, Real.norm_eq_abs, abs_mul, abs_of_nonneg hh]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right habs hh
  exact hcoordinate.trans (by
    rw [dist_eq_norm]
    exact norm_le_pi_norm _ i)

/-- Distinct closed grid cubes have disjoint open interiors. -/
theorem grid_balls_disjoint {d : ℕ} {base : Fin d → ℝ} {h : ℝ}
    {index other : Fin d → ℤ} (hh : 0 ≤ h) (hne : index ≠ other) :
    Disjoint (ball (gridCenter base h index) (h / 2))
      (ball (gridCenter base h other) (h / 2)) := by
  apply ball_disjoint_ball
  simpa only [add_halves] using gridCenter_separation hh hne

/-- Converting finite coordinate indices to integer lattice indices is injective. -/
theorem fin_grid_index_injective {d m : ℕ} :
    Function.Injective (fun index : Fin d → Fin m => fun i => ((index i).val : ℤ)) := by
  intro x y hxy
  funext i
  apply Fin.ext
  have hi : ((x i).val : ℤ) = ((y i).val : ℤ) := congrFun hxy i
  exact_mod_cast hi

/-- Every point of `[0,m]` lies in a closed unit cell with an index less than positive `m`. -/
theorem exists_fin_cell {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : 0 ≤ y) (hym : y ≤ m) :
    ∃ j : Fin m, (j.val : ℝ) ≤ y ∧ y ≤ (j.val : ℝ) + 1 := by
  by_cases htop : y = m
  · cases m with
    | zero => omega
    | succ m =>
      refine ⟨Fin.last m, ?_, ?_⟩
      · simp only [Fin.val_last, htop, Nat.cast_add, Nat.cast_one]
        linarith
      · simp only [Fin.val_last, htop, Nat.cast_add, Nat.cast_one, le_rfl]
  · have hylt : y < m := lt_of_le_of_ne hym htop
    have hznonneg : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy
    have hzlt : ⌊y⌋ < (m : ℤ) := Int.floor_lt.mpr hylt
    let j : Fin m := ⟨⌊y⌋.toNat, (Int.toNat_lt_of_ne_zero hm.ne').mpr hzlt⟩
    have hjreal : (j.val : ℝ) = (⌊y⌋ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hznonneg
    refine ⟨j, ?_, ?_⟩
    · rw [hjreal]
      exact Int.floor_le y
    · rw [hjreal]
      exact (Int.lt_floor_add_one y).le

/-- A finite translated grid of closed cubes covers its closed enclosing box. -/
theorem exists_mem_closed_grid_cube {d m : ℕ} (base x : Fin d → ℝ) {h : ℝ}
    (hh : 0 < h) (hm : 0 < m) (hx : ∀ i, base i ≤ x i ∧ x i ≤ base i + (m : ℝ) * h) :
    ∃ index : Fin d → Fin m,
      x ∈ closedBall (gridCenter base h (fun i => (index i).val)) (h / 2) := by
  have hnormalized : ∀ i, 0 ≤ (x i - base i) / h ∧ (x i - base i) / h ≤ m := by
    intro i
    refine ⟨div_nonneg (sub_nonneg.mpr (hx i).1) hh.le, ?_⟩
    apply (div_le_iff₀ hh).mpr
    linarith [(hx i).2]
  choose index hindex using fun i => exists_fin_cell hm (hnormalized i).1 (hnormalized i).2
  refine ⟨index, ?_⟩
  rw [mem_closedBall_iff_norm, pi_norm_le_iff_of_nonneg (div_nonneg hh.le (by norm_num))]
  intro i
  have hlo := (le_div_iff₀ hh).mp (hindex i).1
  have hup := (div_le_iff₀ hh).mp (hindex i).2
  rw [Real.norm_eq_abs, abs_le]
  dsimp only [Pi.sub_apply, gridCenter]
  push_cast
  constructor <;> linarith

/-- Every closed cell of a finite translated grid stays inside its enclosing closed box. -/
theorem closed_grid_cube_bounds {d m : ℕ} (base : Fin d → ℝ) {h : ℝ}
    (hh : 0 ≤ h) (index : Fin d → Fin m) {x : Fin d → ℝ}
    (hx : x ∈ closedBall (gridCenter base h (fun i => (index i).val)) (h / 2)) :
    ∀ i, base i ≤ x i ∧ x i ≤ base i + (m : ℝ) * h := by
  have hnorm := (pi_norm_le_iff_of_nonneg (div_nonneg hh (by norm_num))).mp
    (mem_closedBall_iff_norm.mp hx)
  intro i
  have hi := hnorm i
  rw [Real.norm_eq_abs, abs_le] at hi
  have hnonneg : (0 : ℝ) ≤ (index i).val := Nat.cast_nonneg _
  have htop : ((index i).val : ℝ) + 1 ≤ m := by exact_mod_cast (index i).isLt
  have hlo := mul_nonneg hnonneg hh
  have hup := mul_le_mul_of_nonneg_right htop hh
  dsimp only [Pi.sub_apply, gridCenter] at hi
  push_cast at hi
  constructor <;> nlinarith

end CubeCovers
