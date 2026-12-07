import SchubertSandwich.Paper.RationalTargetFP
import SchubertSandwich.Paper.RationalTargetMembership

/-! # Exact rational affine displacements at a tested center -/

noncomputable section

namespace Sandwich.RationalTargetRecord

open Complexity CubeCovers LinearProgramming

attribute [local irreducible] inputDimension rationalTargetCommonDen rationalTargetCommonNum
  centerScale

variable (x : RationalTargetRecord)

/-- The numerator of the affine solution's displacement from its center. -/
def displacementNum (i : ℕ) : ℤ :=
  safeInverseMulVecNum x.matrix x.dim x.combinedScale x.residual i

/-- The common positive denominator of every displacement coordinate. -/
def displacementDen : ℤ := safeInverseDen x.matrix x.dim * x.combinedScale

private theorem combinedScale_pos : 0 < x.combinedScale :=
  mul_pos (rationalTargetCommonDen_pos _ _) (centerScale_pos _ _)

/-- The displacement denominator is positive even if the inverse test rejects. -/
theorem displacementDen_pos : 0 < x.displacementDen :=
  mul_pos (safeInverseDen_pos _ _) x.combinedScale_pos

private theorem inverseActionWidth_le :
    inverseWordWidth x.dim x.comparisonBudget x.comparisonBudget + x.comparisonBudget ≤ x.width :=
  inverseTestWidth_action x.width_ge_comparison

/-- Every displacement numerator fits the inverse test's working width. -/
theorem displacementNum_fits (i : ℕ) : Fits x.width (x.displacementNum i) :=
  safeInverseMulVecNum_fits (fun a _ b _ => x.matrix_bound a b)
    x.combinedScale x.combinedScale_bound x.residual (fun j _ => x.residual_bound j)
    x.inverseActionWidth_le i

/-- The common positive displacement denominator fits the same working width. -/
theorem displacementDen_fits : Fits x.width x.displacementDen := by
  apply fits_of_abs_le_two_pow (abs_mul_le_two_pow
    (safeInverseDen_abs_le (d := x.dim) (fun a _ b _ => x.matrix_bound a b)) x.combinedScale_bound)
  have hW := x.inverseActionWidth_le
  unfold inverseWordWidth at hW
  omega

private theorem rescale (a : ℤ) :
    ((x.targetDen * a : ℤ) : ℚ) / (x.combinedScale : ℚ) = (a : ℚ) / (x.scale : ℚ) := by
  have h : (x.targetDen : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (rationalTargetCommonDen_pos _ _).ne'
  simp only [RationalTargetRecord.combinedScale, Int.cast_mul]
  exact mul_div_mul_left _ _ h

private theorem matrixRatio (a b : Fin x.dim) :
    x.data.linear a b = (x.matrix a b : ℚ) / (x.combinedScale : ℚ) :=
  (x.rescale (x.jacobian a b)).symm

private theorem targetRatio (j : Fin x.dim) :
    (x.targetNum j : ℚ) / (x.targetDen : ℚ) =
      ((x.scale * x.targetNum j : ℤ) : ℚ) / (x.combinedScale : ℚ) := by
  have hs : (x.scale : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (centerScale_pos _ _).ne'
  simp only [RationalTargetRecord.combinedScale, Int.cast_mul, mul_comm (x.targetDen : ℚ)]
  exact (mul_div_mul_left _ _ hs).symm

/-- Solving the affine equation gives its exact real displacement in common-denominator form. -/
theorem displacement_eq (h : x.Pass) (i : Fin x.dim) :
    x.data.realInverse (x.target - x.data.realValue) i =
      (x.displacementNum i : ℝ) / (x.displacementDen : ℝ) := by
  let t : Fin x.dim → ℚ := fun j => (x.targetNum j : ℚ) / (x.targetDen : ℚ)
  let T (j : ℕ) := x.scale * x.targetNum j
  let V (j : ℕ) := x.targetDen * x.value j
  have hV (j : Fin x.dim) : x.data.value j = (V j : ℚ) / (x.combinedScale : ℚ) :=
    (x.rescale (x.value j)).symm
  have hT (j : Fin x.dim) : t j = (T j : ℚ) / (x.combinedScale : ℚ) := x.targetRatio j
  have hregular := (rationalAffine_det_iff x.data x.matrix x.combinedScale
    x.combinedScale_pos.ne' x.matrixRatio).mp (x.pass_iff.mp h).1
  have hreal : (fun j => ((t - x.data.value) j : ℝ)) = x.target - x.data.realValue := by
    ext j
    rw [Pi.sub_apply, Pi.sub_apply, Rat.cast_sub]
    rfl
  have hact := rationalAffine_inverse_action x.data x.matrix x.combinedScale
    x.combinedScale_pos.ne' x.matrixRatio hregular V T hV i
  simp_rw [← hT] at hact
  have hnum : x.displacementNum i = inverseMulVecNum x.matrix x.dim x.combinedScale
      (fun j => T j - V j) i :=
    safeInverseMulVecNum_of_regular _ _ _ _ _ hregular
  have hden : x.displacementDen = inverseDen x.matrix x.dim * x.combinedScale := by
    rw [displacementDen, safeInverseDen_of_regular _ _ hregular]
  rw [← hreal, x.data.realInverse_cast, hnum, hden]
  have hcast := congrArg (fun r : ℚ => (r : ℝ)) hact
  simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Int.cast_mul] using hcast

variable {X : List Bool → RationalTargetRecord}
  (hZ : (fun y => (X y).instanceCode) ∈ FP)
  (hP : UnaryFn fun y => (X y).exponent)
  (hCenter : CenterFP X)
  (hY : (fun y => (X y).targetCode) ∈ FP)

include hZ hP hCenter hY

/-- Each displacement numerator is computed as a word at the record's working width. -/
theorem displacementNum_wordFn {I : List Bool → ℕ} (hI : UnaryFn I) :
    WordFn (fun y => (X y).width) fun y => (X y).displacementNum (I y) :=
  safeInverseMulVecNum_wordFn
    (U := fun y => (X y).comparisonBudget) (V := fun y => (X y).comparisonBudget)
    (width_unary hZ hP hCenter hY) (dim_unary hZ) hI (combinedScale_wordFn hZ hP hCenter hY)
    (matrixWords_mem_FP hZ hP hCenter hY) (fun _ => rfl)
    (fun y a _ b _ => (X y).matrix_bound a b)
    (fun y => (Nat.le_add_right _ _).trans (X y).inverseActionWidth_le)
    (residual_wordFn hZ hP hCenter hY)

/-- The common displacement denominator is computed at the same working width. -/
theorem displacementDen_wordFn :
    WordFn (fun y => (X y).width) fun y => (X y).displacementDen := by
  have hden := safeInverseDen_wordFn
    (U := fun y => (X y).comparisonBudget) (V := fun y => (X y).comparisonBudget)
    (B := fun y => (X y).matrix) (width_unary hZ hP hCenter hY) (dim_unary hZ)
    (matrixWords_mem_FP hZ hP hCenter hY) (fun _ => rfl)
    (fun y a _ b _ => (X y).matrix_bound a b)
    (fun y => (Nat.le_add_right _ _).trans (X y).inverseActionWidth_le)
  exact hden.mul (combinedScale_wordFn hZ hP hCenter hY)

end Sandwich.RationalTargetRecord
