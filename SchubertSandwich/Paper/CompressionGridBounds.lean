import SchubertSandwich.Paper.CompressionParameters
import SchubertSandwich.Paper.GridOffsets
import SchubertSandwich.Paper.SamplingGrids
import Mathlib.Analysis.Real.Sqrt

/-! # Dyadic bit bounds for the grid offsets

The target spacing is the cube of the source spacing. The ambient intervals have width
proportional to the source spacing, and the pivot interval has width proportional to
its three-halves power. Their strict binary bounds give the two field widths.
-/

namespace Sandwich

/-- The first grid center and the target spacing generate every target coordinate. -/
theorem targetCenter_eq_indexed (n s : ℕ) (t : TargetIndex n s) (i : Fin (coordinateDimension n)) :
    targetCenter n s t i =
      indexedGridPoint (-targetRadius n + targetMesh n s / 2) (targetMesh n s) (t i).val := by
  unfold targetCenter indexedGridPoint
  ring

private theorem targetMesh_cube (n s : ℕ) :
    (targetMesh n s : ℝ) = (sourceMesh n s : ℝ) ^ 3 := by
  rw [targetMesh_cast, sourceMesh_cast, targetPrecision, inv_pow, ← pow_mul,
    Nat.mul_comm (sourcePrecision n s) 3]

private theorem ordinary_scaled_mesh (n s : ℕ) :
    (2 : ℝ) ^ (2 * sourcePrecision n s) * targetMesh n s = sourceMesh n s := by
  rw [sourceMesh_cast, targetMesh_cast, targetPrecision,
    show 3 * sourcePrecision n s = 2 * sourcePrecision n s + sourcePrecision n s by omega,
    pow_add]
  field_simp

private theorem pivot_scaled_mesh (n s : ℕ) :
    (sourceMesh n s : ℝ) * Real.sqrt (sourceMesh n s) ≤
      (2 : ℝ) ^ ((3 * sourcePrecision n s + 1) / 2) * targetMesh n s := by
  let p := sourcePrecision n s
  let k := (3 * p + 1) / 2
  let h : ℝ := sourceMesh n s
  change h * Real.sqrt h ≤ (2 : ℝ) ^ k * targetMesh n s
  have hh : 0 < h := by
    change (0 : ℝ) < (sourceMesh n s : ℝ)
    exact_mod_cast sourceMesh_pos n s
  have hm : (targetMesh n s : ℝ) = h ^ 3 := targetMesh_cube n s
  have hp : 3 * p ≤ 2 * k := by dsimp [k]; omega
  have hpow : (2 : ℝ) ^ (3 * p) ≤ (2 : ℝ) ^ (2 * k) :=
    pow_le_pow_right₀ (by norm_num) hp
  have hb : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * k) * h ^ 3 := by
    rw [← hm, targetMesh_cast, targetPrecision, ← div_eq_mul_inv]
    exact (one_le_div (by positivity)).mpr hpow
  rw [hm]
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
  calc
    (h * Real.sqrt h) ^ 2 = h ^ 3 := by
      rw [mul_pow, Real.sq_sqrt hh.le]
      ring
    _ ≤ (2 : ℝ) ^ (2 * k) * h ^ 3 * h ^ 3 := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ h ^ 3)
    _ = ((2 : ℝ) ^ k * h ^ 3) ^ 2 := by
      rw [mul_pow, ← pow_mul, Nat.mul_comm k 2]
      ring

/-- Ambient coordinate intervals fit the prescribed nonpivot offset width. -/
theorem ordinaryOffset_width {n : ℕ} (hn : 0 < n) (s : ℕ) :
    2 * ((coverBound n : ℝ) + 1) * (sourceMesh n s : ℝ) <
      (2 : ℝ) ^ ordinaryOffsetBits n (sourcePrecision n s) * targetMesh n s := by
  have hd : 1 ≤ coordinateDimension n := coordinateDimension_pos hn
  have hfactor : 2 * (coverBound n + 1) ≤ slabWidthFactor n := by
    unfold slabWidthFactor
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (Nat.le_mul_self _)
  have hc : (2 : ℝ) * ((coverBound n : ℝ) + 1) < (2 : ℝ) ^ compressionOverhead n := by
    exact_mod_cast hfactor.trans_lt (slabWidthFactor_lt_two_pow n)
  have hh : (0 : ℝ) < sourceMesh n s := by exact_mod_cast sourceMesh_pos n s
  calc
    _ < (2 : ℝ) ^ compressionOverhead n * (sourceMesh n s : ℝ) :=
      mul_lt_mul_of_pos_right hc hh
    _ = _ := by
      rw [ordinaryOffsetBits, pow_add, ← ordinary_scaled_mesh n s]
      ring

/-- The common three-case slab width fits the prescribed pivot offset field. -/
theorem pivotOffset_width (n s : ℕ) :
    (slabWidthFactor n : ℝ) * ((sourceMesh n s : ℝ) * Real.sqrt (sourceMesh n s)) <
      (2 : ℝ) ^ pivotOffsetBits n (sourcePrecision n s) * targetMesh n s := by
  have hc : (slabWidthFactor n : ℝ) < (2 : ℝ) ^ compressionOverhead n := by
    exact_mod_cast slabWidthFactor_lt_two_pow n
  have hh : (0 : ℝ) < sourceMesh n s := by exact_mod_cast sourceMesh_pos n s
  have hs : 0 < (sourceMesh n s : ℝ) * Real.sqrt (sourceMesh n s) :=
    mul_pos hh (Real.sqrt_pos.2 hh)
  calc
    _ < (2 : ℝ) ^ compressionOverhead n *
        ((sourceMesh n s : ℝ) * Real.sqrt (sourceMesh n s)) := mul_lt_mul_of_pos_right hc hs
    _ ≤ (2 : ℝ) ^ compressionOverhead n *
        ((2 : ℝ) ^ ((3 * sourcePrecision n s + 1) / 2) * targetMesh n s) :=
      mul_le_mul_of_nonneg_left (pivot_scaled_mesh n s) (by positivity)
    _ = _ := by rw [pivotOffsetBits, pow_add]; ring

end Sandwich
