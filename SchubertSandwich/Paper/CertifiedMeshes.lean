import SchubertSandwich.Paper.PrecisionMeshes
import SchubertSandwich.Paper.DyadicMeshMargins
import SchubertSandwich.Paper.DiscrepancyParameters
import SchubertSandwich.CubeCovers.Taylor
import Mathlib.Analysis.Real.Sqrt

/-! # Margins for the single mesh -/

namespace Sandwich

open CubeCovers

/-- The selected mesh implies the numerical margins for the source cubes. -/
theorem meshMargins {n : ℕ} (hn : 0 < n) (s : ℕ) :
    let d : ℝ := coordinateDimension n
    let K : ℝ := coverBound n
    let h : ℝ := sourceMesh n s
    let δ : ℝ := targetMesh n s
    let ε := K * h ^ 2 / 4
    h ≤ 1 / (1000 * d * (K + 1)) ∧ h ≤ 1 / 32 ∧
    δ = h ^ 3 ∧ δ ≤ K * h ^ 2 / 32 ∧
    δ + δ * h / 2 + K * h ^ 2 / 8 < ε ∧
    K * h / 2 + δ < 1 / 2 ∧
    Real.sqrt d * (δ + (K + 1) * h) ≤ 2 * d * (K + 1) * h ∧
    2 * d * (K + 1) * h < 1 / 100 := by
  let d : ℝ := coordinateDimension n
  let K : ℝ := coverBound n
  let h : ℝ := sourceMesh n s
  have hd : 0 < d := by
    change (0 : ℝ) < (coordinateDimension n : ℝ)
    exact_mod_cast coordinateDimension_pos hn
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hh : 0 < h := by
    change (0 : ℝ) < (sourceMesh n s : ℝ)
    exact_mod_cast sourceMesh_pos n s
  have hpow : 1000 * d * (K + 1) ≤ (2 : ℝ) ^ sourcePrecision n s := by
    dsimp only [d, K]
    exact_mod_cast (sourcePrecision_admissible n s).2.2.1
  have hsmall : h ≤ 1 / (1000 * d * (K + 1)) := by
    change (sourceMesh n s : ℝ) ≤ 1 / (1000 * d * (K + 1))
    rw [sourceMesh_cast, one_div]
    exact (inv_le_inv₀ (by positivity) (by positivity)).2 hpow
  dsimp only
  rw [targetMesh_eq_sourceCube]
  exact meshMargins_at hn h hh hsmall

end Sandwich
