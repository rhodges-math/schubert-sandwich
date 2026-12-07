import SchubertSandwich.Paper.CompressionGridScale
import SchubertSandwich.Paper.CompressionSlabEndpoint

/-! # The decoded integer row and its finite-coordinate description

Both the ordinary-coordinate sum and the final row action use the same pivot
as the rational slab. Removing the pivot from the sum leaves the nonpivot
coordinates unchanged when the pivot index is decoded.
-/

noncomputable section

namespace Sandwich

open CubeCovers Complexity
open scoped BigOperators

/-- The homogeneous integer description of the decoder's slab in positive dimension. -/
def decoderIntSlab (code : List Bool) (hd : 0 < coordinateDimension (decoderRank code)) :
    DiscrepancySlab ℤ (coordinateDimension (decoderRank code)) :=
  compressionSlabData (rawCoefficientMatrix (compressionWire code))
    (coordinateDimension (decoderRank code)) hd (decoderDenominator code) (decoderRadiusNum code)
    (decoderErrorNum code) (coverBound (decoderRank code)) (decoderSlabCase code)
    (compressionRow code) (compressionSign code)

/-- The integer slab stores the same pivot that the raw decoder uses. -/
theorem decoderIntSlab_pivot (code : List Bool) (hd : 0 < coordinateDimension (decoderRank code)) :
    (decoderIntSlab code hd).pivot.val = decoderPivot code := by
  unfold decoderIntSlab decoderPivot compressionSlabData
  rfl

/-- The integer slab stores the same row entries that the raw decoder uses. -/
theorem decoderIntSlab_row (code : List Bool) (hd : 0 < coordinateDimension (decoderRank code))
    (j : Fin (coordinateDimension (decoderRank code))) :
    (decoderIntSlab code hd).row j = decoderSlabRow code j.val := rfl

/-- The lower endpoint is the cleared decoder field. -/
theorem decoderIntSlab_lower (code : List Bool) (hd : 0 < coordinateDimension (decoderRank code)) :
    (decoderIntSlab code hd).lower = decoderSlabLower code := rfl

/-- The upper endpoint is the cleared decoder field. -/
theorem decoderIntSlab_upper (code : List Bool) (hd : 0 < coordinateDimension (decoderRank code)) :
    (decoderIntSlab code hd).upper = decoderSlabUpper code := rfl

/-- The ambient radius is the cleared decoder field. -/
theorem decoderIntSlab_radius (code : List Bool) (hd : 0 < coordinateDimension (decoderRank code)) :
    (decoderIntSlab code hd).radius = decoderSlabRadius code := rfl

attribute [local irreducible] decoderIntSlab decoderRank compressionWire rawCoefficientValue
  decoderPivot decoderSlabRow decoderOrdinaryIndex decoderCoordinate

private theorem sum_range_skip {d : ℕ} (p : Fin d) (f : ℕ → ℤ) :
    (∑ j ∈ Finset.range d, if j = p.val then 0 else f j) =
      ∑ j ∈ Finset.univ.erase p, f j.val := by
  classical
  have hfilter : Finset.univ.filter (fun j : Fin d => j ≠ p) = Finset.univ.erase p := by
    ext j
    simp
  rw [← Fin.sum_univ_eq_sum_range (fun j => if j = p.val then 0 else f j) d,
    ← hfilter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j = p
  · rw [hj, ite_eq_left rfl, ite_eq_right (fun h => h rfl)]
  · have hj' : j.val ≠ p.val := fun h => hj (Fin.ext h)
    rw [ite_eq_right hj', ite_eq_left hj]

/-- The integer action before the pivot is the sum over the erased coordinate set. -/
theorem decoderRowRest_eq_erase (code : List Bool)
    (hd : 0 < coordinateDimension (decoderRank code)) :
    let I := decoderIntSlab code hd
    decoderRowRest code = ∑ j ∈ Finset.univ.erase I.pivot, I.row j *
      (decoderCoordinate code (decoderOrdinaryIndex code j.val) -
        rawCoefficientValue (compressionWire code) j.val) := by
  dsimp only
  unfold decoderRowRest
  rw [← decoderIntSlab_pivot code hd]
  simp only [decoderIntSlab_row]
  exact sum_range_skip (decoderIntSlab code hd).pivot (fun j => decoderSlabRow code j *
    (decoderCoordinate code (decoderOrdinaryIndex code j) -
      rawCoefficientValue (compressionWire code) j))

/-- The final integer row value is exactly the row applied to the entire decoded residual. -/
theorem decoderRowValue_eq_sum (code : List Bool)
    (hd : 0 < coordinateDimension (decoderRank code)) :
    let I := decoderIntSlab code hd
    decoderRowValue code = ∑ j, I.row j *
      (decoderCoordinate code (decoderIndex code j.val) -
        rawCoefficientValue (compressionWire code) j.val) := by
  classical
  let I := decoderIntSlab code hd
  let term := fun j : Fin (coordinateDimension (decoderRank code)) =>
    I.row j * (decoderCoordinate code (decoderIndex code j.val) -
      rawCoefficientValue (compressionWire code) j.val)
  change decoderRowValue code = ∑ j, term j
  have hrest := decoderRowRest_eq_erase code hd
  dsimp only at hrest
  have hsum : decoderRowRest code = ∑ j ∈ Finset.univ.erase I.pivot, term j := by
    rw [hrest]
    apply Finset.sum_congr rfl
    intro j hj
    have hp : I.pivot.val = decoderPivot code := decoderIntSlab_pivot code hd
    have hj' : j.val ≠ decoderPivot code :=
      fun h => (Finset.mem_erase.mp hj).1 (Fin.ext (h.trans hp.symm))
    dsimp only [term]
    have hpoint : decoderIndex code j.val = decoderOrdinaryIndex code j.val := by
      rw [decoderIndex, ite_eq_right hj']
    rw [hpoint]
  rw [decoderRowValue, hsum]
  have hpoint : term I.pivot = decoderSlabRow code (decoderPivot code) *
      (decoderCoordinate code (decoderIndex code (decoderPivot code)) -
        rawCoefficientValue (compressionWire code) (decoderPivot code)) := by
    dsimp only [term, I]
    rw [decoderIntSlab_row, decoderIntSlab_pivot]
  rw [← hpoint]
  exact Finset.sum_erase_add _ _ (Finset.mem_univ I.pivot)

end Sandwich
