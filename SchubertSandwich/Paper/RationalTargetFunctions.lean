import SchubertSandwich.Paper.RationalTargetBounds
import SchubertSandwich.Encodings.WordWidths

/-! # Polynomial-time words and matrices for rational targets -/

noncomputable section

namespace Sandwich.RationalTargetRecord

open Complexity Encodings LinearProgramming

attribute [local irreducible] inputDimension cubeCenterWorkingWidth cubeCenterCoordinateNumerator
  cubeCenterMarkerNumerator dyadicCenterWorkingWidth dyadicCenterCoordinateNumerator
  dyadicCenterMarkerNumerator

/-- The evaluated center data have polynomial-time word queries at a common width. -/
structure CenterFP (X : List Bool → RationalTargetRecord) : Prop where
  /-- The center arithmetic width is polynomial-time in unary. -/
  width : UnaryFn fun y => (X y).centerWidth
  /-- A value or derivative coefficient can be queried after polynomial-time preprocessing. -/
  coordinate {Y : List Bool → List Bool} {I J : List Bool → ℕ}
      (hY : Y ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
      WordFn (fun y => (X (Y y)).centerWidth) fun y => (X (Y y)).centerCoordinate (I y) (J y)
  /-- The center distance estimate is a polynomial-time word. -/
  marker : WordFn (fun y => (X y).centerWidth) fun y => (X y).centerMarker

/-- Center data queries remain polynomial-time after preprocessing the input. -/
theorem CenterFP.comp {X : List Bool → RationalTargetRecord} (h : CenterFP X)
    {Y : List Bool → List Bool} (hY : Y ∈ FP) : CenterFP (X ∘ Y) where
  width := h.width.comp hY
  coordinate hT hI hJ := h.coordinate (mem_FP_comp hT hY) hI hJ
  marker := h.marker.comp hY

/-- Evaluation of ordinary grid witnesses provides the reusable center-data queries. -/
theorem onGrid_centerFP {Z G T : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) (hG : G ∈ FP) :
    CenterFP fun y => onGrid (Z y) (P y) (G y) (T y) := by
  refine ⟨cubeCenterWorkingWidth_unary hZ hP, ?_, cubeCenterMarkerNumerator_wordFn hZ hG hP⟩
  intro Y I J hY hI hJ
  change WordFn (fun y => cubeCenterWorkingWidth (Z (Y y)) (P (Y y))) fun y =>
    cubeCenterCoordinateNumerator (Z (Y y)) (P (Y y))
      (fixedFields (P (Y y)) (coordinateDimension (inputDimension (Z (Y y)))) (G (Y y))) (I y) (J y)
  exact cubeCenterCoordinateNumerator_wordFn (mem_FP_comp hY hZ)
    (mem_FP_comp hY hG) (hP.comp hY) hI hJ

/-- Evaluation at any signed dyadic center provides the same center-data interface. -/
theorem atDyadicCenter_centerFP {Z G T C : List Bool → List Bool} {P E : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) (hE : UnaryFn E) (hC : C ∈ FP) :
    CenterFP fun y => atDyadicCenter (Z y) (P y) (G y) (T y) (E y) (C y) := by
  refine ⟨dyadicCenterWorkingWidth_unary hZ hP hE hC, ?_,
    dyadicCenterMarkerNumerator_wordFn hZ hP hE hC⟩
  intro Y I J hY hI hJ
  change WordFn (fun y => dyadicCenterWorkingWidth (Z (Y y)) (P (Y y)) (E (Y y)) (C (Y y)))
    fun y => dyadicCenterCoordinateNumerator (Z (Y y)) (P (Y y)) (E (Y y)) (C (Y y)) (I y) (J y)
  exact dyadicCenterCoordinateNumerator_wordFn (mem_FP_comp hY hZ)
    (hP.comp hY) (hE.comp hY) (mem_FP_comp hY hC) hI hJ

variable {X : List Bool → RationalTargetRecord}
  (hZ : (fun y => (X y).instanceCode) ∈ FP)
  (hP : UnaryFn fun y => (X y).exponent)
  (hCenter : CenterFP X)
  (hY : (fun y => (X y).targetCode) ∈ FP)

include hZ

/-- The coordinate dimension is computed in unary in polynomial time. -/
theorem dim_unary : UnaryFn fun y => (X y).dim :=
  coordinateDimension_unary (inputDimension_unary hZ)

include hP hCenter hY

/-- The unscaled magnitude budget is computed in unary in polynomial time. -/
theorem inputBudget_unary : UnaryFn fun y => (X y).inputBudget := by
  unfold inputBudget
  have hrank := inputDimension_unary hZ
  have htarget := rationalTargetFieldWidth_unary hY
  exact ((((((UnaryFn.const 3).mul (centerScaleExponent_unary hrank hP)).add
    (coverBound_unary hrank)).add hCenter.width).add
    ((dim_unary hZ).mul htarget)).add ((UnaryFn.const 2).mul htarget)).add (UnaryFn.const 2)

/-- The rescaled comparison budget is computed in unary in polynomial time. -/
theorem comparisonBudget_unary : UnaryFn fun y => (X y).comparisonBudget :=
  ((UnaryFn.const 4).mul (inputBudget_unary hZ hP hCenter hY)).add (UnaryFn.const 1)

/-- The working width for the three exact tests is computable in unary. -/
theorem width_unary : UnaryFn fun y => (X y).width := by
  unfold width
  have hd := dim_unary hZ
  have hb := comparisonBudget_unary hZ hP hCenter hY
  have hs : UnaryFn fun y => (X y).slabBudget :=
    (hd.add (inverseMinorExp_unary hd hb)).add ((UnaryFn.const 3).mul hb)
  exact ((inverseTestWidth_unary hd hb hb hb hb hb hb hb).add
    ((UnaryFn.const 12).mul ((hd.add hs).add (UnaryFn.const 1)))).add
    (inputBudget_unary hZ hP hCenter hY)

/-- The center denominator can be written at the working width. -/
theorem scale_wordFn : WordFn (fun y => (X y).width) fun y => (X y).scale :=
  centerScale_wordFn (inputDimension_unary hZ) hP (width_unary hZ hP hCenter hY)

/-- The conditioning numerator can be written at the working width. -/
theorem budget_wordFn : WordFn (fun y => (X y).width) fun y => (X y).budget :=
  centerGoodNum_wordFn (inputDimension_unary hZ) hP (width_unary hZ hP hCenter hY)

/-- The failed-test box multiplier can be written at the working width. -/
theorem boxScale_wordFn : WordFn (fun y => (X y).width) fun y => (X y).boxScale :=
  (WordFn.ofNat (width_unary hZ hP hCenter hY) (coverBound_unary (inputDimension_unary hZ))).add
    (WordFn.const (width_unary hZ hP hCenter hY) 1)

private theorem targetDen_wordFn : WordFn (fun y => (X y).width) fun y => (X y).targetDen :=
  rationalTargetCommonDen_wordFn hY (width_unary hZ hP hCenter hY) (dim_unary hZ)
    (fun y => (X y).width_ge_target)

/-- The two denominators can be multiplied at the working width. -/
theorem combinedScale_wordFn :
    WordFn (fun y => (X y).width) fun y => (X y).combinedScale :=
  (targetDen_wordFn hZ hP hCenter hY).mul (scale_wordFn hZ hP hCenter hY)

/-- The rescaled half-mesh numerator can be written at the working width. -/
theorem radius_wordFn : WordFn (fun y => (X y).width) fun y => (X y).radius :=
  (targetDen_wordFn hZ hP hCenter hY).mul
    (centerRadiusNum_wordFn (inputDimension_unary hZ) hP (width_unary hZ hP hCenter hY))

/-- The rescaled affine-error numerator can be written at the working width. -/
theorem error_wordFn : WordFn (fun y => (X y).width) fun y => (X y).error :=
  (targetDen_wordFn hZ hP hCenter hY).mul
    (centerErrorNum_wordFn (inputDimension_unary hZ) hP (width_unary hZ hP hCenter hY))

/-- An indexed coefficient of the center Jacobian is a polynomial-time word. -/
theorem jacobian_wordFn {I J : List Bool → ℕ} (hI : UnaryFn I) (hJ : UnaryFn J) :
    WordFn (fun y => (X y).width) fun y => (X y).jacobian (I y) (J y) :=
  (hCenter.coordinate id_mem_FP (hJ.add (UnaryFn.const 1)) hI).widen
    (width_unary hZ hP hCenter hY) (fun y => (X y).width_ge_center)
    (fun y => (X y).coordinate_fits _ _)

/-- An indexed entry of the rescaled Jacobian is a polynomial-time word. -/
theorem matrix_wordFn {I J : List Bool → ℕ} (hI : UnaryFn I) (hJ : UnaryFn J) :
    WordFn (fun y => (X y).width) fun y => (X y).matrix (I y) (J y) :=
  (targetDen_wordFn hZ hP hCenter hY).mul (jacobian_wordFn hZ hP hCenter hY hI hJ)

/-- A cleared target displacement can be written at the working width. -/
theorem residual_wordFn :
    WordFn (fun y => (X (pairFst y)).width) fun y =>
      (X (pairFst y)).residual (pairSnd y).length := by
  have hw := (width_unary hZ hP hCenter hY).comp pairFst_mem_FP
  have ht := rationalTargetCommonNum_wordFn (mem_FP_comp pairFst_mem_FP hY) hw
    ((dim_unary hZ).comp pairFst_mem_FP) UnaryFn.idx
    (fun y => (X (pairFst y)).width_ge_target)
  have hv := (hCenter.coordinate pairFst_mem_FP (UnaryFn.const 0) UnaryFn.idx).widen hw
    (fun y => (X (pairFst y)).width_ge_center) (fun y => (X (pairFst y)).coordinate_fits _ _)
  exact (((scale_wordFn hZ hP hCenter hY).comp pairFst_mem_FP).mul ht).sub
    (((targetDen_wordFn hZ hP hCenter hY).comp pairFst_mem_FP).mul hv)

/-- The marker numerator can be written at the working width. -/
theorem marker_wordFn : WordFn (fun y => (X y).width) fun y =>
    (X y).centerMarker :=
  hCenter.marker.widen (width_unary hZ hP hCenter hY) (fun y => (X y).width_ge_center)
    (fun y => (X y).marker_fits)

/-- The unscaled integer Jacobian can be serialized in polynomial time. -/
theorem jacobianWords_mem_FP :
    (fun y => matStr (X y).width (X y).jacobian (X y).dim (X y).dim) ∈ FP := by
  have hd := dim_unary hZ
  apply matStr_mem_FP (W := fun y => (X y).width) (M := fun y => (X y).jacobian) hd hd
  exact jacobian_wordFn (mem_FP_comp pairFst_mem_FP hZ) (hP.comp pairFst_mem_FP)
    (hCenter.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hY)
    (UnaryFn.idx.div (hd.comp pairFst_mem_FP)) (UnaryFn.idx.mod (hd.comp pairFst_mem_FP))

/-- The target-rescaled Jacobian can be serialized in polynomial time. -/
theorem matrixWords_mem_FP :
    (fun y => matStr (X y).width (X y).matrix (X y).dim (X y).dim) ∈ FP := by
  have hd := dim_unary hZ
  apply matStr_mem_FP (W := fun y => (X y).width) (M := fun y => (X y).matrix) hd hd
  exact matrix_wordFn (mem_FP_comp pairFst_mem_FP hZ) (hP.comp pairFst_mem_FP)
    (hCenter.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hY)
    (UnaryFn.idx.div (hd.comp pairFst_mem_FP)) (UnaryFn.idx.mod (hd.comp pairFst_mem_FP))

attribute [local irreducible] centerScale width comparisonBudget inverseWordWidth

/-- The normal numerator at an indexed coordinate is a polynomial-time word. -/
theorem normal_wordFn :
    WordFn (fun y => (X (pairFst y)).width) fun y =>
      (X (pairFst y)).normal (pairSnd y).length := by
  let Q y := X (pairFst y)
  let coefficients y := matStr (X y).width (X y).jacobian (X y).dim (X y).dim
  have hc : coefficients ∈ FP := jacobianWords_mem_FP (X := X) hZ hP hCenter hY
  have hm : coefficients ∘ pairFst ∈ FP := mem_FP_comp pairFst_mem_FP hc
  have hw := (width_unary hZ hP hCenter hY).comp pairFst_mem_FP
  have hwidth (y : List Bool) :
      inverseWordWidth (Q y).dim (Q y).comparisonBudget (Q y).comparisonBudget ≤ (Q y).width :=
    (Nat.le_add_right (inverseWordWidth (Q y).dim (Q y).comparisonBudget (Q y).comparisonBudget)
      (Q y).comparisonBudget).trans (inverseTestWidth_action (Q y).width_ge_comparison)
  change WordFn (fun y => (Q y).width) fun y =>
    slabNormalNumerator (Q y).jacobian (Q y).dim (Q y).scale (pairSnd y).length
  exact slabNormalNumerator_wordFn (W := fun y => (Q y).width) (Dim := fun y => (Q y).dim)
    (Scale := fun y => (Q y).scale) (B := fun y => (Q y).jacobian)
    (U := fun y => (Q y).comparisonBudget) (V := fun y => (Q y).comparisonBudget)
    (X := coefficients ∘ pairFst)
    hw ((dim_unary hZ).comp pairFst_mem_FP) UnaryFn.idx
    ((scale_wordFn hZ hP hCenter hY).comp pairFst_mem_FP)
    (fun y => (Q y).lift_bound (Q y).scale_bound) hm (fun _ => rfl)
    (fun y i _ j _ => (Q y).lift_bound ((Q y).jacobian_bound i j)) hwidth

end Sandwich.RationalTargetRecord
