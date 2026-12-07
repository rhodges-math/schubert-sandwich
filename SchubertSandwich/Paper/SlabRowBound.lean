import SchubertSandwich.Paper.CubePredicates
import SchubertSandwich.CubeCovers.RationalTests

/-! # The normalized row bound for a bad cube -/

namespace Sandwich

open CubeCovers LinearProgramming Matrix

/-- The computed slab normal has unit sup norm and the stated small row-action norm. -/
theorem slabNormalBound_spec :
    ∀ (n p : ℕ), 2 ≤ n → ∀ data : RationalAffineData (coordinateDimension n),
      ¬dyadicCubeGood p data →
      let normal := fun i => (slabNormal data.linear i : ℝ)
      ‖normal‖ = 1 ∧
        rowOneNorm (normal ᵥ* data.linear.map (algebraMap ℚ ℝ)) ≤
          4 * (coordinateDimension n : ℝ) *
            ((dyadicCubeEvalError p : ℝ) + (coverBound n : ℝ) * (dyadicCubeSide p : ℝ)) := by
  intro n p hn data hbad
  dsimp only
  have hd : 0 < coordinateDimension n := coordinateDimension_pos (by omega)
  refine ⟨norm_slabNormal_cast data.linear hd, ?_⟩
  let σ := dyadicCubeEvalError p + (coverBound n : ℚ) * dyadicCubeSide p
  have hσ : 0 ≤ σ := by
    dsimp only [σ, dyadicCubeEvalError, dyadicCubeSide]
    positivity
  have hfailed : data.linear.det = 0 ∨
      ¬∀ i, (∑ j, |data.linear⁻¹ i j|) * σ ≤ 1 / 4 := by
    by_cases hdet : data.linear.det = 0
    · exact Or.inl hdet
    · right
      intro hr
      apply hbad
      change data.Good (dyadicCubeEvalError p : ℝ) (coverBound n : ℝ) (dyadicCubeSide p : ℝ)
      rw [← Rat.cast_natCast, data.good_cast_iff]
      apply (data.rationalGood_iff_rows _ _ _ hσ).mpr
      refine ⟨hdet, ?_⟩
      simpa only [rationalMatrixInverse_eq_inv] using hr
  have hb := slabNormal_cast_row_bound data.linear hd σ hσ hfailed
  simpa only [σ, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] using hb

end Sandwich
