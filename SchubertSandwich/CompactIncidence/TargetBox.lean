import Mathlib.Data.Nat.Log
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # The dyadic target box

The open coordinate box has the prescribed inverse power-of-two radius. Distances
to it use the Euclidean realization of its real coordinate carrier.
-/

namespace CompactIncidence

open scoped Classical

/-- The inverse power-of-two radius determined by the ceiling logarithm of `100 n`. -/
noncomputable def beta (n : ℕ) : ℝ := ((2 : ℝ) ^ Nat.clog 2 (100 * n))⁻¹

/-- The open target box in the original real coordinate carrier. -/
def targetBox (n : ℕ) : Set (Fin (2 * (n * n)) → ℝ) :=
  Set.pi Set.univ (fun _ => Set.Ioo (-beta n) (beta n))

/-- The dyadic target radius is positive in every dimension. -/
theorem beta_pos (n : ℕ) : 0 < beta n := by
  unfold beta
  positivity

/-- For a positive matrix size, the dyadic radius is at most `1/(100 n)`. -/
theorem beta_le {n : ℕ} (hn : 0 < n) : beta n ≤ 1 / (100 * (n : ℝ)) := by
  have hpower : (100 * n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (100 * n) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (100 * n)
  unfold beta
  rw [one_div]
  exact inv_anti₀ (by positivity) hpower

/-- Membership in the box means strict membership in each coordinate interval. -/
theorem mem_targetBox {n : ℕ} {y : Fin (2 * (n * n)) → ℝ} :
    y ∈ targetBox n ↔ ∀ i, -beta n < y i ∧ y i < beta n := by
  simp [targetBox]

/-- The zero coordinate vector belongs to the target box. -/
theorem zero_mem_targetBox (n : ℕ) : (0 : Fin (2 * (n * n)) → ℝ) ∈ targetBox n := by
  exact mem_targetBox.mpr fun _ => ⟨neg_neg_of_pos (beta_pos n), beta_pos n⟩

/-- The target box is open in the original real coordinate space. -/
theorem isOpen_targetBox (n : ℕ) : IsOpen (targetBox n) :=
  isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo

/-- The target box is convex. -/
theorem convex_targetBox (n : ℕ) : Convex ℝ (targetBox n) :=
  convex_pi fun _ _ => convex_Ioo _ _

/-- The target box is preconnected. -/
theorem isPreconnected_targetBox (n : ℕ) : IsPreconnected (targetBox n) :=
  (convex_targetBox n).isPreconnected

/-- The Euclidean image of the target box is nonempty. -/
theorem targetBox_euclidean_nonempty (n : ℕ) :
    (WithLp.toLp 2 '' targetBox n).Nonempty :=
  ⟨WithLp.toLp 2 0, Set.mem_image_of_mem _ (zero_mem_targetBox n)⟩

/-- The radius of the box in Euclidean coordinates. -/
theorem targetBox_norm_le_sqrt_dim {n : ℕ} {y : Fin (2 * (n * n)) → ℝ}
    (hy : y ∈ targetBox n) :
    ‖WithLp.toLp 2 y‖ ≤ Real.sqrt (2 * ((n : ℝ) * n)) * beta n := by
  have hcoord (i : Fin (2 * (n * n))) : ‖y i‖ ^ 2 ≤ beta n ^ 2 := by
    have habs : |y i| < beta n := abs_lt.mpr (mem_targetBox.mp hy i)
    exact (sq_le_sq₀ (norm_nonneg _) (beta_pos n).le).mpr habs.le
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (beta_pos n).le)).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _ : Fin (2 * (n * n)), beta n ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
    _ = _ := by simp [Nat.cast_mul]

/-- A bound on the distance to the box increases its Euclidean radius by at most that bound. -/
theorem norm_le_targetBox_radius_add_infDist {n : ℕ} (y : Fin (2 * (n * n)) → ℝ) :
    ‖WithLp.toLp 2 y‖ ≤ Real.sqrt (2 * ((n : ℝ) * n)) * beta n +
      Metric.infDist (WithLp.toLp 2 y) (WithLp.toLp 2 '' targetBox n) := by
  apply sub_le_iff_le_add'.mp
  apply (Metric.le_infDist (targetBox_euclidean_nonempty n)).mpr
  rintro _ ⟨z, hz, rfl⟩
  have htriangle := dist_triangle (WithLp.toLp 2 y) (WithLp.toLp 2 z) 0
  rw [dist_zero_right, dist_zero_right] at htriangle
  linarith [targetBox_norm_le_sqrt_dim hz]

/-- Every point of the target box has Euclidean norm less than one fiftieth. -/
theorem targetBox_norm_lt {n : ℕ} (hn : 0 < n)
    {y : Fin (2 * (n * n)) → ℝ} (hy : y ∈ targetBox n) :
    ‖WithLp.toLp 2 y‖ < (1 / 50 : ℝ) := by
  have hcoord (i : Fin (2 * (n * n))) : ‖y i‖ ^ 2 ≤ beta n ^ 2 := by
    have habs : |y i| < beta n := abs_lt.mpr (mem_targetBox.mp hy i)
    exact (sq_le_sq₀ (norm_nonneg _) (beta_pos n).le).mpr habs.le
  have hsum : ‖WithLp.toLp 2 y‖ ^ 2 ≤ (2 * (n * n) : ℕ) * beta n ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc
      _ ≤ ∑ _ : Fin (2 * (n * n)), beta n ^ 2 := Finset.sum_le_sum fun i _ => hcoord i
      _ = _ := by simp
  have hnbeta : (n : ℝ) * beta n ≤ 1 / 100 := by
    have hbound := beta_le hn
    have hnreal : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 100 * n)).mp at hbound
    nlinarith
  have hnonneg : 0 ≤ (n : ℝ) * beta n := mul_nonneg (Nat.cast_nonneg n) (beta_pos n).le
  have hsq : ((n : ℝ) * beta n) ^ 2 ≤ (1 / 100 : ℝ) ^ 2 :=
    (sq_le_sq₀ hnonneg (by norm_num : (0 : ℝ) ≤ 1 / 100)).mpr hnbeta
  have hnormSq : ‖WithLp.toLp 2 y‖ ^ 2 < (1 / 50 : ℝ) ^ 2 := by
    push_cast at hsum
    nlinarith
  exact (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 50)).mp hnormSq

end CompactIncidence
