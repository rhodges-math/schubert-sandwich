import SchubertSandwich.Paper.CompressionFields
import SchubertSandwich.Paper.CompressionGridBounds
import SchubertSandwich.CubeCovers.DiscrepancySlab
import SchubertSandwich.CubeCovers.DiscrepancyIntervals

/-! # Encoding points in a discrepancy slab

The nonpivot coordinates are read from their ambient intervals. They determine
the pivot interval, which supplies the last coordinate. An exact offset width
prevents reduction modulo its field radix on any point of the slab.
-/

namespace Sandwich

open CubeCovers

/-- The first center of the common target grid. -/
def targetGridBase (n s : ℕ) : ℚ := -targetRadius n + targetMesh n s / 2

/-- The short offset decoded for a nonpivot coordinate, using the ambient interval. -/
def shortGridOrdinary (n s : ℕ) (S : DiscrepancySlab ℚ (coordinateDimension n))
    (f : Fin (coordinateDimension n) → ℚ) (code : List Bool)
    (i : Fin (coordinateDimension n)) : ℕ :=
  firstGridIndex (targetGridBase n s) (targetMesh n s) (f i - S.radius) +
    shortSeedOrdinary n (sourcePrecision n s) code (nonpivotOrdinal S.pivot.val i.val)

/-- Decode all target indices, using the decoded nonpivot coordinates in the last interval. -/
def shortGridIndices (n s : ℕ) (S : DiscrepancySlab ℚ (coordinateDimension n))
    (f : Fin (coordinateDimension n) → ℚ) (code : List Bool)
    (i : Fin (coordinateDimension n)) : ℕ :=
  if i = S.pivot then
    let x := fun j => indexedGridPoint (targetGridBase n s) (targetMesh n s)
      (shortGridOrdinary n s S f code j)
    firstGridIndex (targetGridBase n s) (targetMesh n s) (S.pivotLower f x) +
      shortSeedPivot n (sourcePrecision n s) code
  else shortGridOrdinary n s S f code i

/-- The encoder stores the displacement from the start of each ambient interval. -/
def gridOrdinaryField (n s : ℕ) (S : DiscrepancySlab ℚ (coordinateDimension n))
    (f : Fin (coordinateDimension n) → ℚ) (t : TargetIndex n s)
    (j : Fin (coordinateDimension n - 1)) : Fin (2 ^ ordinaryOffsetBits n (sourcePrecision n s)) :=
  let i : Fin (coordinateDimension n) :=
    ⟨nonpivotAt S.pivot.val j.val, (nonpivotAt_bounds S.pivot.isLt j.isLt).1⟩
  Fin.ofNat _ (gridOffset (targetGridBase n s) (targetMesh n s) (f i - S.radius) (t i).val)

/-- The encoder stores the displacement from the selected pivot interval. -/
def gridPivotField (n s : ℕ) (S : DiscrepancySlab ℚ (coordinateDimension n))
    (f : Fin (coordinateDimension n) → ℚ) (t : TargetIndex n s) :
    Fin (2 ^ pivotOffsetBits n (sourcePrecision n s)) :=
  Fin.ofNat _ (gridOffset (targetGridBase n s) (targetMesh n s)
    (S.pivotLower f (targetCenter n s t)) (t S.pivot).val)

/-- The slab point description, including all permutations and its complete cube-slot witness. -/
def packShortGrid (n s : ℕ) (S : DiscrepancySlab ℚ (coordinateDimension n))
    (f : Fin (coordinateDimension n) → ℚ) (t : TargetIndex n s)
    (permutations cube : List Bool) (slot : Fin (2 ^ slotBits n))
    (row : Fin (2 ^ Nat.clog 2 (coordinateDimension n))) (sgn : Bool) : List Bool :=
  packShortSeed n (sourcePrecision n s) permutations cube slot row sgn
    (gridOrdinaryField n s S f t) (gridPivotField n s S f t)

/-- The geometric encoding uses exactly the prescribed short length. -/
theorem length_packShortGrid (n s : ℕ) (S : DiscrepancySlab ℚ (coordinateDimension n))
    (f : Fin (coordinateDimension n) → ℚ) (t : TargetIndex n s)
    (permutations cube : List Bool) (slot : Fin (2 ^ slotBits n))
    (row : Fin (2 ^ Nat.clog 2 (coordinateDimension n))) (sgn : Bool)
    (hpermutations : permutations.length = permutationFieldBits n)
    (hcube : cube.length = coordinateDimension n * sourcePrecision n s) :
    (packShortGrid n s S f t permutations cube slot row sgn).length =
      shortSeedBits n (sourcePrecision n s) :=
  length_packShortSeed n (sourcePrecision n s) permutations cube slot row sgn _ _
    hpermutations hcube

/-- A point of a slab is recovered from its compressed offsets. -/
theorem shortGridIndices_pack {n : ℕ} (hn : 0 < n) (s : ℕ)
    (S : DiscrepancySlab ℚ (coordinateDimension n)) (f : Fin (coordinateDimension n) → ℚ)
    (t : TargetIndex n s) (permutations cube : List Bool) (slot : Fin (2 ^ slotBits n))
    (row : Fin (2 ^ Nat.clog 2 (coordinateDimension n))) (sgn : Bool)
    (hpermutations : permutations.length = permutationFieldBits n)
    (hcube : cube.length = coordinateDimension n * sourcePrecision n s)
    (horder : S.lower ≤ S.upper) (hpivot : S.row S.pivot ≠ 0)
    (hpoint : targetCenter n s t ∈ S.region f)
    (hrad : (S.radius : ℝ) ≤ ((coverBound n : ℝ) + 1) * (sourceMesh n s : ℝ))
    (hwidth : ((S.pivotUpper f (targetCenter n s t) -
      S.pivotLower f (targetCenter n s t) : ℚ) : ℝ) ≤
      (slabWidthFactor n : ℝ) * ((sourceMesh n s : ℝ) * Real.sqrt (sourceMesh n s)))
    (padding : List Bool) (i : Fin (coordinateDimension n)) :
    shortGridIndices n s S f
      (packShortGrid n s S f t permutations cube slot row sgn ++ padding) i = (t i).val := by
  let code := packShortGrid n s S f t permutations cube slot row sgn ++ padding
  have hread := fields_packShortSeed n (sourcePrecision n s) permutations cube slot row sgn
    (gridOrdinaryField n s S f t) (gridPivotField n s S f t) hpermutations hcube padding
  have hpoint' := (S.mem_region_iff f (targetCenter n s t) horder hpivot).mp hpoint
  have ht (j : Fin (coordinateDimension n)) :
      targetCenter n s t j = indexedGridPoint (targetGridBase n s) (targetMesh n s) (t j).val :=
    targetCenter_eq_indexed n s t j
  have ho (j : Fin (coordinateDimension n)) (hj : j ≠ S.pivot) :
      shortGridOrdinary n s S f code j = (t j).val := by
    have hnot : j.val ≠ S.pivot.val := fun h => hj (Fin.ext h)
    let k : Fin (coordinateDimension n - 1) :=
      ⟨nonpivotOrdinal S.pivot.val j.val, nonpivotOrdinal_lt S.pivot.isLt j.isLt hnot⟩
    have hk : (⟨nonpivotAt S.pivot.val k.val, (nonpivotAt_bounds S.pivot.isLt k.isLt).1⟩ :
        Fin (coordinateDimension n)) = j := Fin.ext (nonpivotAt_ordinal hnot)
    obtain ⟨hlo, hhi⟩ := hpoint'.1 j
    rw [ht] at hlo hhi
    have hlocal : f j + S.radius - (f j - S.radius) <
        ((2 ^ ordinaryOffsetBits n (sourcePrecision n s) : ℕ) : ℚ) * targetMesh n s := by
      have hr : 2 * (S.radius : ℝ) <
          (2 : ℝ) ^ ordinaryOffsetBits n (sourcePrecision n s) * targetMesh n s := by
        calc
          2 * (S.radius : ℝ) ≤
              2 * (((coverBound n : ℝ) + 1) * (sourceMesh n s : ℝ)) :=
            mul_le_mul_of_nonneg_left hrad (by norm_num)
          _ = 2 * ((coverBound n : ℝ) + 1) * (sourceMesh n s : ℝ) := by ring
          _ < _ := ordinaryOffset_width hn s
      rw [show f j + S.radius - (f j - S.radius) = 2 * S.radius by ring]
      exact_mod_cast hr
    have hbound := gridOffset_lt_pow (targetMesh_pos n s) hlo hhi hlocal
    change firstGridIndex (targetGridBase n s) (targetMesh n s) (f j - S.radius) +
      shortSeedOrdinary n (sourcePrecision n s) code k.val = (t j).val
    have hfield : shortSeedOrdinary n (sourcePrecision n s) code k.val =
        (gridOrdinaryField n s S f t k).val := hread.2.2.2.1 k
    rw [hfield]
    simp only [gridOrdinaryField, hk, Fin.val_ofNat, Nat.mod_eq_of_lt hbound]
    exact add_gridOffset (targetMesh_pos n s) hlo
  change shortGridIndices n s S f code i = _
  by_cases hi : i = S.pivot
  · subst i
    rw [shortGridIndices, ite_eq_left rfl]
    dsimp only
    let x := fun j => indexedGridPoint (targetGridBase n s) (targetMesh n s)
      (shortGridOrdinary n s S f code j)
    have hlower : S.pivotLower f x = S.pivotLower f (targetCenter n s t) := by
      apply S.pivotLower_congr f x (targetCenter n s t)
      intro j hj
      dsimp only [x]
      rw [ho j hj]
      exact (ht j).symm
    obtain ⟨hlo, hhi⟩ := hpoint'.2
    rw [ht] at hlo hhi
    have hlocal : S.pivotUpper f (targetCenter n s t) - S.pivotLower f (targetCenter n s t) <
        ((2 ^ pivotOffsetBits n (sourcePrecision n s) : ℕ) : ℚ) * targetMesh n s := by
      exact_mod_cast hwidth.trans_lt (pivotOffset_width n s)
    have hbound := gridOffset_lt_pow (targetMesh_pos n s) hlo hhi hlocal
    have hp : shortSeedPivot n (sourcePrecision n s) code = (gridPivotField n s S f t).val :=
      hread.2.2.2.2
    change firstGridIndex (targetGridBase n s) (targetMesh n s) (S.pivotLower f x) +
      shortSeedPivot n (sourcePrecision n s) code = _
    rw [hlower, hp]
    simp only [gridPivotField, Fin.val_ofNat, Nat.mod_eq_of_lt hbound]
    exact add_gridOffset (targetMesh_pos n s) hlo
  · simpa only [shortGridIndices, ite_eq_right hi] using ho i hi

end Sandwich
