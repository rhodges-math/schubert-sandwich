import SchubertSandwich.Paper.CompressionSlabTransport

/-! # Homogeneous pivot endpoint

The exact rational lower endpoint, multiplied by the coordinate denominator, is obtained
by dividing the cleared integer row bounds after subtracting the nonpivot contribution.
-/

namespace Sandwich

open CubeCovers Matrix
open scoped BigOperators

private theorem homogeneous_endpoint (D c r u a q b v z : ℚ)
    (hD : D ≠ 0) (hc : c ≠ 0) (hr : v = c * r)
    (hu : z = c * D * u) (hq : b = c * D * q) :
    D * (a / D + (q - u) / r) = a + (b - z) / v := by
  rw [hr, hu, hq]
  by_cases hz : r = 0
  · simp only [hz, mul_zero, div_zero, add_zero]
    field_simp
  · field_simp

/-- Scale the rational lower pivot endpoint to the cleared integer-coordinate formula. -/
theorem compressionSlab_pivotLower_scaled {d : ℕ}
    (I : DiscrepancySlab ℤ d) (S : DiscrepancySlab ℚ d) (D : ℤ) (c : ℚ)
    (hD : 0 < D) (hc : 0 < c) (hpivot : S.pivot = I.pivot)
    (hrow : ∀ i, (I.row i : ℚ) = c * S.row i)
    (hlower : (I.lower : ℚ) = c * D * S.lower)
    (hupper : (I.upper : ℚ) = c * D * S.upper) (F T : Fin d → ℤ) :
    let j := I.pivot
    let off : ℤ := ∑ i ∈ Finset.univ.erase j, I.row i * (T i - F i)
    (D : ℚ) * S.pivotLower (fun i => (F i : ℚ) / D) (fun i => (T i : ℚ) / D) =
      min ((F j : ℚ) + ((I.lower : ℚ) - (off : ℚ)) / (I.row j : ℚ))
        ((F j : ℚ) + ((I.upper : ℚ) - (off : ℚ)) / (I.row j : ℚ)) := by
  let off : ℤ := ∑ i ∈ Finset.univ.erase I.pivot, I.row i * (T i - F i)
  have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hoff : (off : ℚ) = c * D *
      S.offPivot (fun i => (F i : ℚ) / D) (fun i => (T i : ℚ) / D) := by
    simp only [off, DiscrepancySlab.offPivot, hpivot, Int.cast_sum, Int.cast_mul, Int.cast_sub]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hrow i]
    field_simp
  dsimp only
  unfold DiscrepancySlab.pivotLower
  rw [hpivot, mul_min_of_nonneg _ _ (show (0 : ℚ) ≤ D by exact_mod_cast hD.le)]
  congr 1
  · exact homogeneous_endpoint (D : ℚ) c (S.row I.pivot)
      (S.offPivot (fun i => (F i : ℚ) / D) (fun i => (T i : ℚ) / D))
      (F I.pivot) S.lower I.lower (I.row I.pivot) off hDQ hc.ne'
      (hrow I.pivot) hoff hlower
  · exact homogeneous_endpoint (D : ℚ) c (S.row I.pivot)
      (S.offPivot (fun i => (F i : ℚ) / D) (fun i => (T i : ℚ) / D))
      (F I.pivot) S.upper I.upper (I.row I.pivot) off hDQ hc.ne'
      (hrow I.pivot) hoff hupper

end Sandwich
