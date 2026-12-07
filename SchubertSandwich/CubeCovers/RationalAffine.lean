import SchubertSandwich.CubeCovers.Affine
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Finset.Max

/-! # Rational affine data for one source cube

The three verifier outputs determine one real affine map and one real marker estimate.
The data contain coefficients only, without certificates or extra witnesses.
-/

namespace CubeCovers

open Matrix

/-- The largest absolute rational row sum, with zero included for empty row families. -/
def rationalRowSumMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) : ℚ :=
  (insert 0 (Finset.univ.image (fun i => ∑ j, |A i j|))).max' (by simp)

/-- The rational maximum row sum is nonnegative, including in dimension zero. -/
theorem rationalRowSumMax_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    0 ≤ rationalRowSumMax A := by
  exact Finset.le_max' _ 0 (Finset.mem_insert_self _ _)

/-- Every absolute row sum is bounded by the rational maximum. -/
theorem rowSum_le_rationalRowSumMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    (∑ j, |A i j|) ≤ rationalRowSumMax A := by
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

/-- The maximum is zero or equals one of the absolute row sums. -/
theorem rationalRowSumMax_eq_zero_or_row {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    rationalRowSumMax A = 0 ∨ ∃ i, rationalRowSumMax A = ∑ j, |A i j| := by
  have hm : rationalRowSumMax A ∈ insert 0 (Finset.univ.image (fun i => ∑ j, |A i j|)) :=
    Finset.max'_mem _ _
  rcases Finset.mem_insert.mp hm with hzero | hrow
  · exact Or.inl hzero
  · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hrow
    exact Or.inr ⟨i, hi.symm⟩

section OperatorNorm

open scoped Matrix.Norms.Operator

/-- Casting the rational row maximum gives the operator norm on real sup coordinates. -/
theorem cast_rationalRowSumMax {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) :
    (rationalRowSumMax A : ℝ) =
      ‖(Matrix.mulVecLin (A.map (algebraMap ℚ ℝ))).toContinuousLinearMap‖ := by
  let M := A.map (algebraMap ℚ ℝ)
  let C := rationalRowSumMax A
  let B : NNReal := ⟨(C : ℝ), by exact_mod_cast rationalRowSumMax_nonneg A⟩
  have hrow (i : Fin m) : (∑ j, ‖M i j‖₊) ≤ B := by
    apply NNReal.coe_le_coe.mp
    change ((∑ j, ‖M i j‖₊ : NNReal) : ℝ) ≤ (C : ℝ)
    have hcast : ((∑ j, |A i j| : ℚ) : ℝ) ≤ (C : ℝ) := by
      exact_mod_cast rowSum_le_rationalRowSumMax A i
    simpa [M, -Rat.norm_cast_real, Real.norm_eq_abs] using hcast
  have hsup : (Finset.univ.sup (fun i : Fin m => ∑ j, ‖M i j‖₊) : NNReal) ≤ B :=
    Finset.sup_le (fun i _ => hrow i)
  have hupper : ‖M‖ ≤ (C : ℝ) := by
    rw [Matrix.linfty_opNorm_def]
    exact_mod_cast hsup
  have hlower : (C : ℝ) ≤ ‖M‖ := by
    rcases rationalRowSumMax_eq_zero_or_row A with hzero | ⟨i, hi⟩
    · change (rationalRowSumMax A : ℝ) ≤ ‖M‖
      rw [hzero, Rat.cast_zero]
      exact norm_nonneg M
    · have hsuprow : (∑ j, ‖M i j‖₊) ≤
          Finset.univ.sup (fun k : Fin m => ∑ j, ‖M k j‖₊) :=
        Finset.le_sup (f := fun k : Fin m => ∑ j, ‖M k j‖₊) (Finset.mem_univ i)
      have hcast : (C : ℝ) = ((∑ j, ‖M i j‖₊ : NNReal) : ℝ) := by
        change (rationalRowSumMax A : ℝ) = _
        rw [hi]
        simp [M, -Rat.norm_cast_real, Real.norm_eq_abs]
      rw [hcast, Matrix.linfty_opNorm_def]
      exact_mod_cast hsuprow
  calc
    (C : ℝ) = ‖M‖ := le_antisymm hlower hupper
    _ = ‖(Matrix.mulVecLin M).toContinuousLinearMap‖ := by
      simpa using! Matrix.linfty_opNorm_eq_opNorm M

end OperatorNorm

/-- A computable rational inverse formula, equal to the total nonsingular matrix inverse. -/
def rationalMatrixInverse {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    Matrix (Fin d) (Fin d) ℚ := fun i j => A.adjugate i j / A.det

/-- The explicit rational adjugate formula agrees with the library's total inverse. -/
theorem rationalMatrixInverse_eq_inv {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) :
    rationalMatrixInverse A = A⁻¹ := by
  ext i j
  simp only [rationalMatrixInverse, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul,
    Ring.inverse_eq_inv, div_eq_mul_inv]
  exact mul_comm _ _

/-- The rational value, Jacobian matrix and marker approximation at one cube center. -/
structure RationalAffineData (d : ℕ) where
  /-- The approximated target value. -/
  value : Fin d → ℚ
  /-- The approximated Jacobian matrix. -/
  linear : Matrix (Fin d) (Fin d) ℚ
  /-- The approximated branch marker. -/
  marker : ℚ

namespace RationalAffineData

/-- Interpret integer coefficient numerators at a common denominator, including zero. -/
def ofIntegerData {d : ℕ} (q : ℤ) (A : Matrix (Fin d) (Fin d) ℤ)
    (V : Fin d → ℤ) (P : ℤ) : RationalAffineData d where
  value i := (V i : ℚ) / q
  linear i j := (A i j : ℚ) / q
  marker := (P : ℚ) / q

/-- The integer-data interpretation preserves its value fraction. -/
@[simp] private theorem ofIntegerData_value {d : ℕ} (q : ℤ) (A : Matrix (Fin d) (Fin d) ℤ)
    (V : Fin d → ℤ) (P : ℤ) (i : Fin d) :
    (ofIntegerData q A V P).value i = (V i : ℚ) / q := rfl

/-- The integer-data interpretation preserves its Jacobian fraction. -/
@[simp] private theorem ofIntegerData_linear {d : ℕ} (q : ℤ) (A : Matrix (Fin d) (Fin d) ℤ)
    (V : Fin d → ℤ) (P : ℤ) (i j : Fin d) :
    (ofIntegerData q A V P).linear i j = (A i j : ℚ) / q := rfl

/-- The integer-data interpretation preserves its marker fraction. -/
@[simp] private theorem ofIntegerData_marker {d : ℕ} (q : ℤ) (A : Matrix (Fin d) (Fin d) ℤ)
    (V : Fin d → ℤ) (P : ℤ) :
    (ofIntegerData q A V P).marker = (P : ℚ) / q := rfl

/-- Interpret the rational target value in the real target coordinates. -/
def realValue {d : ℕ} (data : RationalAffineData d) : Fin d → ℝ :=
  fun i => data.value i

/-- Interpret the rational Jacobian as the continuous real linear map on sup coordinates. -/
noncomputable def realLinear {d : ℕ} (data : RationalAffineData d) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  (Matrix.mulVecLin (data.linear.map (algebraMap ℚ ℝ))).toContinuousLinearMap

/-- The interpreted Jacobian acts by the ordinary row sums. -/
theorem realLinear_apply {d : ℕ} (data : RationalAffineData d) (x : Fin d → ℝ)
    (i : Fin d) :
    data.realLinear x i = ∑ j, (data.linear i j : ℝ) * x j := rfl

/-- Interpret the rational inverse matrix as a continuous real linear map. -/
noncomputable def realInverse {d : ℕ} (data : RationalAffineData d) :
    (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  (Matrix.mulVecLin ((data.linear⁻¹).map (algebraMap ℚ ℝ))).toContinuousLinearMap

/-- The interpreted inverse acts by the ordinary rational inverse row coefficients. -/
theorem realInverse_apply {d : ℕ} (data : RationalAffineData d) (x : Fin d → ℝ)
    (i : Fin d) : data.realInverse x i = ∑ j, ((data.linear⁻¹) i j : ℝ) * x j := rfl

/-- The interpreted inverse agrees with the computable rational inverse on rational vectors. -/
theorem realInverse_cast {d : ℕ} (data : RationalAffineData d) (x : Fin d → ℚ) :
    data.realInverse (fun i => (x i : ℝ)) =
      fun i => ((rationalMatrixInverse data.linear *ᵥ x) i : ℝ) := by
  rw [rationalMatrixInverse_eq_inv]
  ext i
  rw [realInverse_apply]
  simp [Matrix.mulVec, dotProduct]

/-- The exact inverse infinity norm computed solely from rational coefficient arithmetic. -/
def inverseNorm {d : ℕ} (data : RationalAffineData d) : ℚ :=
  rationalRowSumMax (rationalMatrixInverse data.linear)

/-- The computed rational inverse norm is nonnegative. -/
theorem inverseNorm_nonneg {d : ℕ} (data : RationalAffineData d) : 0 ≤ data.inverseNorm :=
  rationalRowSumMax_nonneg _

/-- Casting the computed inverse norm gives the real sup-operator norm. -/
theorem cast_inverseNorm {d : ℕ} (data : RationalAffineData d) :
    (data.inverseNorm : ℝ) = ‖data.realInverse‖ := by
  rw [inverseNorm, rationalMatrixInverse_eq_inv]
  exact cast_rationalRowSumMax _

/-- Casting coefficients preserves singularity and nonsingularity of the Jacobian. -/
theorem real_det_eq_zero_iff {d : ℕ} (data : RationalAffineData d) :
    (data.linear.map (algebraMap ℚ ℝ)).det = 0 ↔ data.linear.det = 0 := by
  have hdet := (RingHom.map_det (algebraMap ℚ ℝ) data.linear).symm
  change (data.linear.map (algebraMap ℚ ℝ)).det = (data.linear.det : ℝ) at hdet
  rw [hdet]
  norm_cast

/-- The interpreted inverse is the real-matrix inverse for a nonsingular Jacobian. -/
theorem realInverse_eq_nonsing_inverse {d : ℕ} (data : RationalAffineData d)
    (hdet : data.linear.det ≠ 0) :
    data.realInverse =
      (Matrix.mulVecLin ((data.linear.map (algebraMap ℚ ℝ))⁻¹)).toContinuousLinearMap := by
  have hprod : data.linear.map (algebraMap ℚ ℝ) *
      (data.linear⁻¹).map (algebraMap ℚ ℝ) = 1 := by
    rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)]
    simp
  have hmatrix := (Matrix.inv_eq_right_inv hprod).symm
  rw [realInverse, hmatrix]

/-- A nonsingular rational Jacobian determines its real linear equivalence. -/
noncomputable def realEquiv {d : ℕ} (data : RationalAffineData d) (hdet : data.linear.det ≠ 0) :
    (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) where
  toFun := data.realLinear
  invFun := data.realInverse
  map_add' := data.realLinear.map_add
  map_smul' := data.realLinear.map_smul
  continuous_toFun := data.realLinear.continuous
  continuous_invFun := data.realInverse.continuous
  left_inv x := by
    change (data.linear⁻¹).map (algebraMap ℚ ℝ) *ᵥ
      (data.linear.map (algebraMap ℚ ℝ) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul,
      data.linear.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet)]
    simp
  right_inv x := by
    change data.linear.map (algebraMap ℚ ℝ) *ᵥ
      ((data.linear⁻¹).map (algebraMap ℚ ℝ) *ᵥ x) = x
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul,
      data.linear.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hdet)]
    simp

/-- The equivalence has exactly the interpreted rational Jacobian as its forward map. -/
@[simp] theorem realEquiv_toContinuousLinearMap {d : ℕ} (data : RationalAffineData d)
    (hdet : data.linear.det ≠ 0) :
    (data.realEquiv hdet).toContinuousLinearMap = data.realLinear := rfl

/-- The inverse equivalence is exactly the interpreted rational inverse matrix. -/
@[simp] theorem realEquiv_symm_toContinuousLinearMap {d : ℕ} (data : RationalAffineData d)
    (hdet : data.linear.det ≠ 0) :
    (data.realEquiv hdet).symm.toContinuousLinearMap = data.realInverse := rfl

/-- The conditioning test combines nonsingularity and the inverse sup norm. -/
def Good {d : ℕ} (data : RationalAffineData d) (δ K h : ℝ) : Prop :=
  data.linear.det ≠ 0 ∧ ‖data.realInverse‖ * (δ + K * h) ≤ 1 / 4

/-- The conditioning cutoff as an entirely rational coefficient test. -/
def RationalGood {d : ℕ} (data : RationalAffineData d) (δ K h : ℚ) : Prop :=
  data.linear.det ≠ 0 ∧ data.inverseNorm * (δ + K * h) ≤ 1 / 4

/-- The rational cutoff is exactly the original real conditioning predicate. -/
theorem good_cast_iff {d : ℕ} (data : RationalAffineData d) (δ K h : ℚ) :
    data.Good (δ : ℝ) (K : ℝ) (h : ℝ) ↔ data.RationalGood δ K h := by
  unfold Good RationalGood
  rw [← cast_inverseNorm]
  have hle : (((data.inverseNorm * (δ + K * h) : ℚ) : ℝ) ≤ ((1 / 4 : ℚ) : ℝ)) ↔
      data.inverseNorm * (δ + K * h) ≤ (1 / 4 : ℚ) := Rat.cast_le
  simpa only [Rat.cast_mul, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
    and_congr (Iff.rfl : data.linear.det ≠ 0 ↔ data.linear.det ≠ 0) hle

/-- Accuracy of rational cube data refers to the value, derivative and marker. -/
def Approximates {d : ℕ} (data : RationalAffineData d)
    (F : (Fin d → ℝ) → (Fin d → ℝ)) (p : (Fin d → ℝ) → ℝ)
    (q : Fin d → ℝ) (δ : ℝ) : Prop :=
  ‖F q - data.realValue‖ ≤ δ ∧ ‖fderiv ℝ F q - data.realLinear‖ ≤ δ ∧
    |p q - (data.marker : ℝ)| ≤ δ

end RationalAffineData

end CubeCovers
