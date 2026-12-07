import SchubertSandwich.CubeCovers.DiscrepancyRational

/-! # Fixed-coordinate interval decoding

Changing the pivot coordinate does not change the interval computed from the other
coordinates. Exact rational regions agree with their real interpretations.
-/

open Matrix

namespace CubeCovers.DiscrepancySlab

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {d : ℕ}

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- The fixed contribution is independent of the pivot coordinate. -/
theorem offPivot_congr (S : DiscrepancySlab 𝕜 d) (f x y : Fin d → 𝕜)
    (hxy : ∀ i, i ≠ S.pivot → x i = y i) : S.offPivot f x = S.offPivot f y := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [hxy i (Finset.mem_erase.mp hi).1]

omit [IsStrictOrderedRing 𝕜] in
/-- The lower interval endpoint depends only on nonpivot coordinates. -/
theorem pivotLower_congr (S : DiscrepancySlab 𝕜 d) (f x y : Fin d → 𝕜)
    (hxy : ∀ i, i ≠ S.pivot → x i = y i) : S.pivotLower f x = S.pivotLower f y := by
  unfold pivotLower
  rw [offPivot_congr S f x y hxy]

/-- Rational points satisfy exactly the same descriptor inequalities after real casting. -/
theorem mem_region_realCast_iff (S : DiscrepancySlab ℚ d) (f x : Fin d → ℚ) :
    (fun i => (x i : ℝ)) ∈ S.realCast.region (fun i => (f i : ℝ)) ↔ x ∈ S.region f := by
  simp only [region, Set.mem_ofPred_eq, realCast, dotProduct, Pi.sub_apply,
    ← Rat.cast_sub, ← Rat.cast_mul, ← Rat.cast_sum, ← Rat.cast_abs, Rat.cast_le]

end CubeCovers.DiscrepancySlab
