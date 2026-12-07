import SchubertSandwich.Paper.AnalyticBounds
import SchubertSandwich.Paper.DyadicMeshMargins
import SchubertSandwich.Paper.CoverBound
import SchubertSandwich.CubeCovers.Taylor
import SchubertSandwich.CubeCovers.RationalAffine

/-! # Affine certificates for the canonical Schubert map

Value, derivative and marker approximation bounds at a rational grid center give
the paper's Taylor enclosure and the uniform derivative and marker errors on its whole cube.
-/

namespace Sandwich

open Set Metric CompactIncidence Schubert.FinPermutation

/-- The full source-mesh bound implies the Taylor error allowance for a half side. -/
theorem affine_mesh_error_lt {n : ℕ} (hn : 0 < n) {h : ℝ} (hh : 0 < h)
    (hsmall : h ≤ 1 / (1000 * coordinateDimension n * ((coverBound n : ℝ) + 1))) :
    CubeCovers.affineError (h ^ 3) (coverBound n) (h / 2) < (coverBound n : ℝ) * h ^ 2 / 4 := by
  have hmargin := (meshMargins_at hn h hh hsmall).2.2.2.2.1
  unfold CubeCovers.affineError
  nlinarith only [hmargin]

/-- The Taylor estimate from the two center bounds and maximum-norm derivative Lipschitz bound. -/
theorem affine_error_on_closedBall {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (q : Fin (coordinateDimension n) → ℝ)
    (data : CubeCovers.RationalAffineData (coordinateDimension n)) {r δ : ℝ}
    (hδ : 0 ≤ δ) (hval : ‖schubertCoords u v w hb q - data.realValue‖ ≤ δ)
    (hderiv : ‖fderiv ℝ (schubertCoords u v w hb) q - data.realLinear‖ ≤ δ)
    {x : Fin (coordinateDimension n) → ℝ} (hx : x ∈ closedBall q r) :
    ‖schubertCoords u v w hb x - data.realValue - data.realLinear (x - q)‖ ≤
      CubeCovers.affineError δ (coverBound n) r := by
  apply CubeCovers.norm_affine_error_le convex_univ (mem_univ q) (mem_univ x)
    hδ (Nat.cast_nonneg _) (mem_closedBall_iff_norm.mp hx)
    (fun z _ => (contDiff_schubertCoords 1 u v w hb).differentiable (by norm_num) z)
    _ hval hderiv
  intro z _
  simpa only [coverBound_cast, coordinateDimension] using
    (analytic_bounds_global n u v w hb z q).2.1

end Sandwich
