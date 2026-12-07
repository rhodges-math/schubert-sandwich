import SchubertSandwich.Paper.SourceCenterFP
import SchubertSandwich.Paper.DyadicMapEvaluation

/-! # Polynomial-time rational data at a dyadic cube center

The value and derivative entries share one denominator and the same framed streams.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming DyadicEvaluation CubeCovers

/-- The unscaled numerator of a value or Jacobian entry at the center. -/
def cubeCenterCoordinateNumerator (z : List Bool) (p : ℕ)
    (index : CubeIndex (inputDimension z) p) (component row : ℕ) : ℤ :=
  integerTargetNumerator (inputDimension z)
    (fun third => cubeCenterEntryNumerator false third z p index component)
    (fun third => cubeCenterEntryNumerator true third z p index component) row

/-- The unscaled numerator of the marker estimate at the center. -/
def cubeCenterMarkerNumerator (z : List Bool) (p : ℕ)
    (index : CubeIndex (inputDimension z) p) : ℤ :=
  integerTraceMarkerNumerator (inputDimension z) (cubeEvaluationPrecision (inputDimension z) p)
    (fun third => cubeCenterEntryNumerator false third z p index 0)

/-- Integer assembly with any nonzero common rescale gives the same coefficient record. -/
theorem cubeCenterData_integer_rescale (z : List Bool) (p : ℕ)
    (index : CubeIndex (inputDimension z) p) (k : ℤ) (hk : k ≠ 0) :
    cubeCenterCoefficientData z p index = RationalAffineData.ofIntegerData
      (k * (2 : ℤ) ^ (cubeEvaluationPrecision (inputDimension z) p + 2))
      (fun i j => k * cubeCenterCoordinateNumerator z p index (j.val + 1) i.val)
      (fun i => k * cubeCenterCoordinateNumerator z p index 0 i.val)
      (k * cubeCenterMarkerNumerator z p index) :=
  rationalCoefficientData.integer_rescale _ _
    (fun third => cubeCenterEntryNumerator false third z p index 0)
    (fun third => cubeCenterEntryNumerator true third z p index 0)
    (fun c third => cubeCenterEntryNumerator false third z p index (c + 1))
    (fun c third => cubeCenterEntryNumerator true third z p index (c + 1)) k hk

/-- One arithmetic width suffices for every center coefficient. -/
def cubeCenterWorkingWidth (z : List Bool) (p : ℕ) : ℕ :=
  dyadicMapWorkingWidth z (cubeEvaluationPrecision (inputDimension z) p) (p + 1)

/-- The guarded center precision can be computed in unary. -/
theorem cubeEvaluationPrecision_unary {Z : List Bool → List Bool}
    {P : List Bool → ℕ} (hZ : Z ∈ FP) (hP : UnaryFn P) :
    UnaryFn fun y => cubeEvaluationPrecision (inputDimension (Z y)) (P y) :=
  (((UnaryFn.const 3).mul hP).add (coordinateDimension_unary (inputDimension_unary hZ))).add
    (UnaryFn.const 4)

/-- The common arithmetic width is computed in unary in polynomial time. -/
theorem cubeCenterWorkingWidth_unary {Z : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) : UnaryFn fun y => cubeCenterWorkingWidth (Z y) (P y) :=
  dyadicMapWorkingWidth_unary hZ (cubeEvaluationPrecision_unary hZ hP) (hP.add (UnaryFn.const 1))

private theorem cubeCenterWorkingWidth_ge_stream (third : Bool) (z : List Bool) (p : ℕ) :
    inputStreamTotalWidth third z (cubeEvaluationPrecision (inputDimension z) p) (p + 1) ≤
      cubeCenterWorkingWidth z p := by
  apply le_trans _ (dyadicMapWorkingWidth_ge_point third _ _ _)
  unfold dyadicPointWorkingWidth
  omega

private theorem cubeCenterWorkingWidth_ge_exponent (z : List Bool) (p : ℕ) :
    p ≤ cubeCenterWorkingWidth z p := by
  apply le_trans _ (dyadicMapWorkingWidth_ge_point false _ _ _)
  unfold dyadicPointWorkingWidth
  omega

/-- Each value or derivative numerator is computed at any sufficient polynomial-time width. -/
theorem cubeCenterCoordinate_wordFn_of_width
    {Z X : List Bool → List Bool} {P C R W : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hP : UnaryFn P) (hC : UnaryFn C) (hR : UnaryFn R)
    (hW : UnaryFn W) (hwidth : ∀ y, cubeCenterWorkingWidth (Z y) (P y) ≤ W y) :
    WordFn W fun y =>
      cubeCenterCoordinateNumerator (Z y) (P y)
        (fixedFields (P y) (coordinateDimension (inputDimension (Z y))) (X y)) (C y) (R y) := by
  let J := fun y => fixedFields (P y) (coordinateDimension (inputDimension (Z y))) (X y)
  have hsrc (y : List Bool) := (cubeCenterWorkingWidth_ge_exponent (Z y) (P y)).trans (hwidth y)
  apply integerTargetNumerator_wordFn
    (N := fun y => inputDimension (Z y))
    (Re := fun y third => cubeCenterEntryNumerator false third (Z y) (P y) (J y) (C y))
    (Im := fun y third => cubeCenterEntryNumerator true third (Z y) (P y) (J y) (C y))
    hW (inputDimension_unary hZ) hR
  · intro third I K hI hK
    exact cubeCenterEntryNumerator_wordFn false third hP hW hC hI hK hZ hX hsrc
      (fun y => (cubeCenterWorkingWidth_ge_stream third (Z y) (P y)).trans (hwidth y))
  · intro third I K hI hK
    exact cubeCenterEntryNumerator_wordFn true third hP hW hC hI hK hZ hX hsrc
      (fun y => (cubeCenterWorkingWidth_ge_stream third (Z y) (P y)).trans (hwidth y))

/-- Each value or derivative numerator is a uniform polynomial-time query. -/
theorem cubeCenterCoordinateNumerator_wordFn {Z X : List Bool → List Bool} {P C R : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hP : UnaryFn P) (hC : UnaryFn C) (hR : UnaryFn R) :
    WordFn (fun y => cubeCenterWorkingWidth (Z y) (P y)) fun y =>
      cubeCenterCoordinateNumerator (Z y) (P y)
        (fixedFields (P y) (coordinateDimension (inputDimension (Z y))) (X y)) (C y) (R y) :=
  cubeCenterCoordinate_wordFn_of_width hZ hX hP hC hR
    (cubeCenterWorkingWidth_unary hZ hP) (fun _ => le_rfl)

/-- The marker numerator is computed at any sufficient polynomial-time width. -/
theorem cubeCenterMarker_wordFn_of_width {Z X : List Bool → List Bool}
    {P W : List Bool → ℕ} (hZ : Z ∈ FP) (hX : X ∈ FP) (hP : UnaryFn P)
    (hW : UnaryFn W) (hwidth : ∀ y, cubeCenterWorkingWidth (Z y) (P y) ≤ W y) :
    WordFn W fun y =>
      cubeCenterMarkerNumerator (Z y) (P y)
        (fixedFields (P y) (coordinateDimension (inputDimension (Z y))) (X y)) := by
  apply integerTraceMarkerNumerator_wordFn
    (N := fun y => inputDimension (Z y)) (A := fun y => cubeEvaluationPrecision
      (inputDimension (Z y)) (P y))
    (Re := fun y third => cubeCenterEntryNumerator false third (Z y) (P y)
      (fixedFields (P y) (coordinateDimension (inputDimension (Z y))) (X y)) 0)
    hW (inputDimension_unary hZ) (cubeEvaluationPrecision_unary hZ hP)
  all_goals
    apply cubeCenterEntryNumerator_wordFn false _ (hP.comp pairFst_mem_FP)
      (hW.comp pairFst_mem_FP) (UnaryFn.const 0) UnaryFn.idx UnaryFn.idx
      (mem_FP_comp pairFst_mem_FP hZ) (mem_FP_comp pairFst_mem_FP hX)
    · intro y
      exact (cubeCenterWorkingWidth_ge_exponent (Z (pairFst y)) (P (pairFst y))).trans
        (hwidth (pairFst y))
    · intro y
      exact (cubeCenterWorkingWidth_ge_stream _ (Z (pairFst y)) (P (pairFst y))).trans
        (hwidth (pairFst y))

/-- The marker numerator is computed by the same center evaluator. -/
theorem cubeCenterMarkerNumerator_wordFn {Z X : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hP : UnaryFn P) :
    WordFn (fun y => cubeCenterWorkingWidth (Z y) (P y)) fun y =>
      cubeCenterMarkerNumerator (Z y) (P y)
        (fixedFields (P y) (coordinateDimension (inputDimension (Z y))) (X y)) :=
  cubeCenterMarker_wordFn_of_width hZ hX hP
    (cubeCenterWorkingWidth_unary hZ hP) (fun _ => le_rfl)

private theorem cubeCenterEntryNumerator_abs_le_budget (imag third : Bool) (z : List Bool)
    (p : ℕ) (index : CubeIndex (inputDimension z) p) (component i j : ℕ) :
    |cubeCenterEntryNumerator imag third z p index component i j| ≤
      (2 : ℤ) ^ dyadicMapScalarBudget z (cubeEvaluationPrecision (inputDimension z) p) (p + 1) := by
  refine (cubeCenterEntryNumerator_abs_le imag third z p index component i j).trans
    (pow_le_pow_right₀ (by norm_num) ?_)
  cases third <;> dsimp only [dyadicMapScalarBudget] <;> omega

/-- Each coordinate numerator fits its arithmetic width. -/
theorem cubeCenterCoordinateNumerator_fits (z : List Bool) (p : ℕ)
    (index : CubeIndex (inputDimension z) p) (component row : ℕ) :
    Fits (cubeCenterWorkingWidth z p) (cubeCenterCoordinateNumerator z p index component row) := by
  apply fits_of_abs_le_two_pow (integerTargetNumerator_abs_le (inputDimension z)
    (dyadicMapScalarBudget z (cubeEvaluationPrecision (inputDimension z) p) (p + 1))
    (fun third => cubeCenterEntryNumerator false third z p index component)
    (fun third => cubeCenterEntryNumerator true third z p index component)
    (fun b i j => cubeCenterEntryNumerator_abs_le_budget false b z p index component i j)
    (fun b i j => cubeCenterEntryNumerator_abs_le_budget true b z p index component i j) row)
  dsimp only [cubeCenterWorkingWidth, dyadicMapWorkingWidth]
  omega

/-- The marker output fits the same arithmetic width. -/
theorem cubeCenterMarkerNumerator_fits (z : List Bool) (p : ℕ)
    (index : CubeIndex (inputDimension z) p) :
    Fits (cubeCenterWorkingWidth z p) (cubeCenterMarkerNumerator z p index) := by
  apply fits_of_abs_le_two_pow (integerTraceMarkerNumerator_abs_le (inputDimension z)
    (cubeEvaluationPrecision (inputDimension z) p)
    (dyadicMapScalarBudget z (cubeEvaluationPrecision (inputDimension z) p) (p + 1))
    (fun third => cubeCenterEntryNumerator false third z p index 0)
    (fun b i j => cubeCenterEntryNumerator_abs_le_budget false b z p index 0 i j))
  dsimp only [cubeCenterWorkingWidth, dyadicMapWorkingWidth]
  omega

end Sandwich
