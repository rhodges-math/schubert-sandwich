import SchubertSandwich.Paper.CompressionGridRecovery
import SchubertSandwich.Paper.CompressionSlabCoverage

/-! # Matching the selected slab and the decoder row

The rational descriptor and the decoder's homogeneous integer row have the same first
maximal pivot. The integer interval is the rational interval multiplied by the positive
row scale and common denominator.
-/

namespace Sandwich

open CubeCovers CubeCovers.DiscrepancySlab

private theorem coverage_row_independent (n s : ℕ)
    (data : RationalAffineData (coordinateDimension n)) (row negative p q) :
    (compressionCoverageSlab n s data row negative p).row =
      (compressionCoverageSlab n s data row negative q).row := by
  classical
  simp only [compressionCoverageSlab, discrepancySlabAt]
  split_ifs <;> rfl

/-- The rational descriptor stores the pivot chosen for its selected row. -/
theorem compressionCoverageSlab_pivot (n s : ℕ)
    (data : RationalAffineData (coordinateDimension n)) (row negative pivot) :
    (compressionCoverageSlab n s data row negative pivot).pivot = pivot := by
  classical
  simp only [compressionCoverageSlab, discrepancySlabAt]
  split_ifs <;> rfl

attribute [local irreducible] decoderRank decoderAccuracy decoderIntSlab compressionWire
  rawCoefficientMatrix compressionSlabData compressionCoverageSlab

/-- The cleared slab is a positive homogeneous scaling and selects the same pivot. -/
theorem decoderSlab_matches (code : List Bool) (hn : 0 < decoderRank code)
    (data : RationalAffineData (coordinateDimension (decoderRank code)))
    (row pivot : Fin (coordinateDimension (decoderRank code))) (negative : Bool)
    (hrow : compressionRow code = row.val) (hnegative : compressionSign code = negative)
    (hB : ∀ i j, data.linear i j =
      (rawCoefficientMatrix (compressionWire code) i.val j.val : ℚ) /
        (predicateDenominator (decoderRank code) (decoderAccuracy code) : ℚ))
    (hfirst : IsFirstAbsMax (compressionCoverageSlab (decoderRank code) (decoderAccuracy code)
      data row negative pivot).row pivot) :
    let I := decoderIntSlab code (coordinateDimension_pos hn)
    let S := compressionCoverageSlab (decoderRank code) (decoderAccuracy code)
      data row negative pivot
    ∃ c : ℚ, 0 < c ∧ S.pivot = I.pivot ∧ (∀ i, (I.row i : ℚ) = c * S.row i) ∧
      (decoderSlabLower code : ℚ) = c * (decoderDenominator code : ℚ) * S.lower ∧
      (decoderSlabUpper code : ℚ) = c * (decoderDenominator code : ℚ) * S.upper ∧
      (decoderSlabRadius code : ℚ) = (decoderDenominator code : ℚ) * S.radius := by
  let n := decoderRank code
  let s := decoderAccuracy code
  let d := coordinateDimension n
  let hd := coordinateDimension_pos hn
  let D := decoderDenominator code
  let B := rawCoefficientMatrix (compressionWire code)
  let I := decoderIntSlab code hd
  let J := compressionSlabData B d hd D (decoderRadiusNum code) (decoderErrorNum code)
    (coverBound n) (decoderSlabCase code) row.val negative
  let S := compressionCoverageSlab n s data row negative pivot
  let Q := compressionCoverageSlab n s data row negative J.pivot
  have hIJ : I = J := by
    unfold I decoderIntSlab J
    rw [hrow, hnegative]
  have hscale : ∃ c : ℚ, 0 < c ∧ (∀ i, (J.row i : ℚ) = c * Q.row i) ∧
      (J.lower : ℚ) = c * (D : ℚ) * Q.lower ∧ (J.upper : ℚ) = c * (D : ℚ) * Q.upper ∧
      (J.radius : ℚ) = (D : ℚ) * Q.radius :=
    compressionSlabData_agrees_coverage n s hn data B hB row negative
  obtain ⟨c, hc, hrows, hlo, hhi, hrad⟩ := hscale
  have hJ : IsFirstAbsMax J.row J.pivot :=
    compressionSlabData_firstAbsMax B d hd D (decoderRadiusNum code) (decoderErrorNum code)
      (coverBound n) (decoderSlabCase code) row.val negative
  have hQ := (compressionSlab_firstAbsMax_iff J.row Q.row c hc hrows J.pivot).mp hJ
  have hp : pivot = J.pivot := by
    have hSQ : S.row = Q.row := coverage_row_independent n s data row negative pivot J.pivot
    have hs : IsFirstAbsMax Q.row pivot := hSQ ▸ hfirst
    exact le_antisymm (hs.2 _ hQ.1) (hQ.2 _ hs.1)
  have hQS : Q = S := congrArg (compressionCoverageSlab n s data row negative) hp.symm
  rw [hQS, ← hIJ] at hrows hlo hhi hrad
  change ∃ c : ℚ, 0 < c ∧ S.pivot = I.pivot ∧ _
  refine ⟨c, hc, ?_, hrows, ?_, ?_, ?_⟩
  · rw [show S.pivot = pivot from compressionCoverageSlab_pivot n s data row negative pivot, hIJ]
    exact hp
  · rwa [← decoderIntSlab_lower code hd]
  · rwa [← decoderIntSlab_upper code hd]
  · rwa [← decoderIntSlab_radius code hd]

end Sandwich
