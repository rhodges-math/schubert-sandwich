import SchubertSandwich.Paper.ParameterBounds
import SchubertSandwich.CompactIncidence.TargetVolume
import SchubertSandwich.CubeCovers.Grid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Concrete finite source and target grids

Grid centers are rational and have exactly the mesh prescribed by the precision functions.
The target centers give one finite grid with one index per coordinate.
-/

namespace Sandwich

/-- The rational source-cube side length. -/
def sourceMesh (n s : ℕ) : ℚ := ((2 : ℚ) ^ sourcePrecision n s)⁻¹

/-- The rational target-grid spacing. -/
def targetMesh (n s : ℕ) : ℚ := ((2 : ℚ) ^ targetPrecision n s)⁻¹

/-- The exact rational representative of the existing target-box radius. -/
def targetRadius (n : ℕ) : ℚ := ((2 : ℚ) ^ Nat.clog 2 (100 * n))⁻¹

/-- The number of binary index bits on each target coordinate. -/
def targetCoordinateBits (n s : ℕ) : ℕ :=
  targetPrecision n s - (Nat.clog 2 (100 * n) - 1)

/-- A source cube on a binary mesh is specified by one fixed-width index per coordinate. -/
abbrev CubeIndex (n p : ℕ) := Fin (coordinateDimension n) → Fin (2 ^ p)

/-- Source cubes at the selected mesh for the requested accuracy. -/
abbrev SourceIndex (n s : ℕ) := CubeIndex n (sourcePrecision n s)

/-- A target grid point is specified by one fixed-width index per coordinate. -/
abbrev TargetIndex (n s : ℕ) :=
  Fin (coordinateDimension n) → Fin (2 ^ targetCoordinateBits n s)

/-- The common geometric witness consists of a source cube and a guarded slot. -/
abbrev CoverWitness (n s : ℕ) := SourceIndex n s × Fin (coefficientCap n)

/-- The rational center of a cube on an arbitrary binary mesh. -/
def dyadicCubeCenter (n p : ℕ) (index : CubeIndex n p) : Fin (coordinateDimension n) → ℚ :=
  fun i => ((index i).val + 1 / 2) * ((2 : ℚ) ^ p)⁻¹

/-- The rational source-cube center at the selected mesh for the requested accuracy. -/
def sourceCenter (n s : ℕ) (index : SourceIndex n s) : Fin (coordinateDimension n) → ℚ :=
  dyadicCubeCenter n (sourcePrecision n s) index

/-- A rational target grid point. -/
def targetCenter (n s : ℕ) (index : TargetIndex n s) : Fin (coordinateDimension n) → ℚ :=
  fun i => -targetRadius n + ((index i).val + 1 / 2) * targetMesh n s

/-- Rational source sides cast to their exact real dyadic values. -/
@[simp] theorem sourceMesh_cast (n s : ℕ) :
    (sourceMesh n s : ℝ) = ((2 : ℝ) ^ sourcePrecision n s)⁻¹ := by
  simp [sourceMesh]

/-- Rational target sides cast to their exact real dyadic values. -/
@[simp] theorem targetMesh_cast (n s : ℕ) :
    (targetMesh n s : ℝ) = ((2 : ℝ) ^ targetPrecision n s)⁻¹ := by
  simp [targetMesh]

/-- The rational target radius represents the canonical real radius. -/
@[simp] theorem targetRadius_cast (n : ℕ) :
    (targetRadius n : ℝ) = CompactIncidence.beta n := by
  simp [targetRadius, CompactIncidence.beta]

/-- The source mesh is strictly positive. -/
theorem sourceMesh_pos (n s : ℕ) : 0 < sourceMesh n s := by
  unfold sourceMesh
  positivity

/-- The target mesh is strictly positive. -/
theorem targetMesh_pos (n s : ℕ) : 0 < targetMesh n s := by
  unfold targetMesh
  positivity

/-- The rational source centers are exactly the centers of the translated real grid. -/
theorem sourceCenter_cast (n s : ℕ) (index : SourceIndex n s) :
    (fun i => (sourceCenter n s index i : ℝ)) =
      CubeCovers.gridCenter 0 (sourceMesh n s) (fun i => (index i).val) := by
  ext i
  simp [sourceCenter, dyadicCubeCenter, sourceMesh, CubeCovers.gridCenter]

/-- The rational target centers are exactly the centers of the translated real grid. -/
theorem targetCenter_cast (n s : ℕ) (index : TargetIndex n s) :
    (fun i => (targetCenter n s index i : ℝ)) =
      CubeCovers.gridCenter (fun _ => -CompactIncidence.beta n) (targetMesh n s)
        (fun i => (index i).val) := by
  ext i
  simp [targetCenter, CubeCovers.gridCenter]

/-- The target grid cardinality on one axis times the spacing is the box side. -/
theorem target_grid_side {n : ℕ} (hn : 0 < n) (s : ℕ) :
    ((2 ^ targetCoordinateBits n s : ℕ) : ℝ) * targetMesh n s =
      2 * CompactIncidence.beta n := by
  have hbits := targetSideExponent_le_targetPrecision n s
  have ha : targetPrecision n s =
      targetCoordinateBits n s + (Nat.clog 2 (100 * n) - 1) := by
    unfold targetCoordinateBits
    omega
  rw [targetMesh_cast, CompactIncidence.target_side_length_dyadic hn, ha, pow_add]
  push_cast
  field_simp

/-- Every chosen target center lies strictly inside the canonical target box. -/
theorem targetCenter_mem_targetBox {n : ℕ} (hn : 0 < n) (s : ℕ)
    (index : TargetIndex n s) :
    (fun i => (targetCenter n s index i : ℝ)) ∈ CompactIncidence.targetBox n := by
  apply CompactIncidence.mem_targetBox.mpr
  intro i
  have hside := target_grid_side hn s
  have hmesh : (0 : ℝ) < targetMesh n s := by exact_mod_cast targetMesh_pos n s
  have hindex : (0 : ℝ) ≤ (index i).val := Nat.cast_nonneg _
  have htop : ((index i).val : ℝ) + 1 ≤ (2 ^ targetCoordinateBits n s : ℕ) := by
    exact_mod_cast (index i).isLt
  have hproduct := mul_le_mul_of_nonneg_right htop hmesh.le
  have hcast : (targetCenter n s index i : ℝ) =
      -CompactIncidence.beta n + (((index i).val : ℝ) + 1 / 2) * targetMesh n s := by
    simp [targetCenter]
  rw [hcast]
  constructor <;> nlinarith

/-- The grid index has (3p+1-lceillog_2(100n)
ceil) bits, at least one. -/
theorem targetCoordinateBits_spec (n s : ℕ) (hn : 2 ≤ n) :
    targetCoordinateBits n s = 3 * sourcePrecision n s + 1 - Nat.clog 2 (100 * n) ∧
      1 ≤ targetCoordinateBits n s := by
  have hbound := targetRadiusExponent_le_sourcePrecision n s
  have hlog : 0 < Nat.clog 2 (100 * n) := Nat.clog_pos (by decide) (by omega)
  unfold targetCoordinateBits targetPrecision
  omega

/-- Each seed coordinate is the midpoint between consecutive grid positions,
measured relative to the center of the target box. -/
theorem seedCenter_spec :
    ∀ n s, 2 ≤ n → ∀ (k : TargetIndex n s) (i : Fin (coordinateDimension n)),
      (targetCenter n s k i : ℝ) =
        (((k i).val : ℝ) + 1 / 2 - 2 ^ (targetCoordinateBits n s - 1)) *
          (sourceMesh n s : ℝ) ^ 3 := by
  intro n s hn k i
  have hbits := (targetCoordinateBits_spec n s hn).2
  have h := target_grid_side (by omega : 0 < n) s
  have he : targetCoordinateBits n s = (targetCoordinateBits n s - 1) + 1 := by omega
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  rw [he, pow_succ] at h
  have hcenter := congrFun (targetCenter_cast n s k) i
  change (targetCenter n s k i : ℝ) = -CompactIncidence.beta n +
    (((k i).val : ℝ) + 1 / 2) * (targetMesh n s : ℝ) at hcenter
  have hm : (targetMesh n s : ℝ) = (sourceMesh n s : ℝ) ^ 3 := by
    rw [targetMesh_cast, sourceMesh_cast, targetPrecision, Nat.mul_comm 3, pow_mul, inv_pow]
  rw [hcenter, ← hm]
  linarith only [h]

end Sandwich
