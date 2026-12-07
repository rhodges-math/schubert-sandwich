import SchubertSandwich.Paper.RationalTargetFunctions

/-! # Polynomial-time affine tests at a binary rational target -/

noncomputable section

namespace Sandwich.RationalTargetRecord

open Complexity Encodings LinearProgramming

variable {X : List Bool → RationalTargetRecord}
  (hZ : (fun y => (X y).instanceCode) ∈ FP)
  (hP : UnaryFn fun y => (X y).exponent)
  (hCenter : CenterFP X)
  (hY : (fun y => (X y).targetCode) ∈ FP)

include hZ hP hCenter hY

attribute [local irreducible] inputDimension centerScale width comparisonBudget inverseWordWidth

/-- The conditioning test is polynomial-time on the decoded cube. -/
theorem pass_fpPred : FPPred fun y => (X y).Pass := by
  let b y := (X y).comparisonBudget
  apply inverseGoodTest_fpPred (W := fun y => (X y).width) (D := fun y => (X y).dim)
    (U := b) (V := b) (T := b) (Q := b) (R := b) (E := b) (Z := b)
    (width_unary hZ hP hCenter hY) (dim_unary hZ)
    (scale_wordFn hZ hP hCenter hY) (budget_wordFn hZ hP hCenter hY) (scale_wordFn hZ hP hCenter hY)
    (fun y => (X y).lift_bound (X y).scale_bound)
    (fun y => (X y).lift_bound (X y).budget_bound)
    (fun y => (X y).lift_bound (X y).scale_bound)
    (jacobianWords_mem_FP hZ hP hCenter hY) (fun _ => rfl)
    (fun y i _ j _ => (X y).lift_bound ((X y).jacobian_bound i j))
    (fun y => (X y).width_ge_comparison)

/-- The exact rational marker cutoff is polynomial-time. -/
theorem retained_fpPred : FPPred fun y => (X y).Retained := by
  apply FPPred.le_of_wordFn (marker_wordFn hZ hP hCenter hY) (scale_wordFn hZ hP hCenter hY)
  intro y
  apply fits_of_abs_le_two_pow (abs_sub_le_two_pow (X y).marker_bound (X y).scale_bound)
  have ha := (X y).width_ge_comparison
  unfold inverseTestWidth comparisonBudget at ha
  omega

/-- The strict inner comparison is polynomial-time. -/
theorem core_fpPred : FPPred fun y => (X y).Core := by
  let b y := (X y).comparisonBudget
  apply inverseInnerTest_fpPred (W := fun y => (X y).width) (D := fun y => (X y).dim)
    (U := b) (V := b) (T := b) (Q := b) (RB := b) (EB := b) (Z := b)
    (width_unary hZ hP hCenter hY) (dim_unary hZ)
    (combinedScale_wordFn hZ hP hCenter hY) (radius_wordFn hZ hP hCenter hY)
    (error_wordFn hZ hP hCenter hY)
    (fun y => (X y).combinedScale_bound) (fun y => (X y).radius_bound) (fun y => (X y).error_bound)
    (matrixWords_mem_FP hZ hP hCenter hY) (fun _ => rfl)
    (fun y i _ j _ => (X y).matrix_bound i j) (residual_wordFn hZ hP hCenter hY)
    (fun y i _ => (X y).residual_bound i) (fun y => (X y).width_ge_comparison)

/-- The closed inverse-coordinate comparison is polynomial-time. -/
theorem inverseOuter_fpPred : FPPred fun y => (X y).InverseOuter := by
  let b y := (X y).comparisonBudget
  apply inverseOuterTest_fpPred (W := fun y => (X y).width) (D := fun y => (X y).dim)
    (U := b) (V := b) (T := b) (Q := b) (RB := b) (EB := b) (Z := b)
    (width_unary hZ hP hCenter hY) (dim_unary hZ)
    (combinedScale_wordFn hZ hP hCenter hY) (radius_wordFn hZ hP hCenter hY)
    (error_wordFn hZ hP hCenter hY)
    (fun y => (X y).combinedScale_bound) (fun y => (X y).radius_bound) (fun y => (X y).error_bound)
    (matrixWords_mem_FP hZ hP hCenter hY) (fun _ => rfl)
    (fun y i _ j _ => (X y).matrix_bound i j) (residual_wordFn hZ hP hCenter hY)
    (fun y i _ => (X y).residual_bound i) (fun y => (X y).width_ge_comparison)

/-- The closed slab comparison is polynomial-time with its computed normal. -/
theorem slabOuter_fpPred : FPPred fun y => (X y).SlabOuter := by
  apply slabBoxTest_fpPred (W := fun y => (X y).width) (N := fun y => (X y).dim)
    (A := fun y => (X y).slabBudget)
    (width_unary hZ hP hCenter hY) (dim_unary hZ) (combinedScale_wordFn hZ hP hCenter hY)
    (boxScale_wordFn hZ hP hCenter hY) (radius_wordFn hZ hP hCenter hY)
    (error_wordFn hZ hP hCenter hY)
    (matrix_wordFn (mem_FP_comp ctx₂_mem_FP hZ) (hP.comp ctx₂_mem_FP)
      (hCenter.comp ctx₂_mem_FP) (mem_FP_comp ctx₂_mem_FP hY) UnaryFn.idx UnaryFn.idxOuter)
    (normal_wordFn hZ hP hCenter hY) (residual_wordFn hZ hP hCenter hY)
    (fun y => (X y).lift_slab_bound (X y).combinedScale_bound)
    (fun y => (X y).lift_slab_bound (X y).boxScale_bound)
    (fun y => (X y).lift_slab_bound (X y).radius_bound)
    (fun y => (X y).lift_slab_bound (X y).error_bound)
    (fun y i j => (X y).lift_slab_bound ((X y).matrix_bound i j))
    (fun y i => (X y).normal_bound i)
    (fun y i => (X y).lift_slab_bound ((X y).residual_bound i))
    (fun y => (X y).width_ge_slab)

end Sandwich.RationalTargetRecord
