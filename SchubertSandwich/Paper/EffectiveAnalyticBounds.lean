import SchubertSandwich.Paper.DyadicTensorAccuracy
import SchubertSandwich.Paper.DyadicEvaluationLengths
import SchubertSandwich.CompactIncidence.EuclideanTensorBounds

/-! # Rational evaluation of values and derivatives

The rational programs give the values and both derivative arrays at the specified precision.
-/

noncomputable section

namespace Sandwich

open CubeCovers CompactIncidence RationalRotations DyadicEvaluation Complexity Encodings
open scoped Matrix.Norms.Frobenius

attribute [local irreducible] inputDimension inputWordLength inputWordLabel inputOccurrenceCount
  inputRhoRow inputStreamNumerator dyadicPointEntryWords dyadicCoordinateWords dyadicMarkerWords

/-- The differences between the rational outputs and the corresponding derivatives. -/
structure DyadicJetErrorArrays (n d : ℕ) where
  /-- Componentwise value error for the pair of incidence matrices. -/
  incidenceValue : (Bool × Bool × Fin n × Fin n) → ℝ
  /-- Componentwise first derivative error for the incidence matrices. -/
  incidenceFirst : (Fin d × Bool × Bool × Fin n × Fin n) → ℝ
  /-- Componentwise second derivative error for the incidence matrices. -/
  incidenceSecond : (Fin d × Fin d × Bool × Bool × Fin n × Fin n) → ℝ
  /-- Value error in the real target coordinates. -/
  coordinateValue : Fin d → ℝ
  /-- First derivative error in the real target coordinates. -/
  coordinateFirst : (Fin d × Fin d) → ℝ
  /-- Second derivative error in the real target coordinates. -/
  coordinateSecond : (Fin d × Fin d × Fin d) → ℝ
  /-- Value error in the squared distance to the identity pair. -/
  distanceValue : ℝ
  /-- First derivative error in the squared distance to the identity pair. -/
  distanceFirst : Fin d → ℝ
  /-- Second derivative error in the squared distance to the identity pair. -/
  distanceSecond : (Fin d × Fin d) → ℝ

/-- The rational and analytic arrays share the same derivative index order. -/
def dyadicJetErrorArrays
    (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)
    (exponent accuracy : ℕ) (p : Fin (coordinateDimension (inputDimension z)) → ℤ) :
    DyadicJetErrorArrays (inputDimension z) (coordinateDimension (inputDimension z)) :=
    let n := inputDimension z
    let d := coordinateDimension n
    let u := inputPermutation 0 z hz
    let v := inputPermutation 1 z hz
    let w := inputPermutation 2 z hz
    let balance := (inputIsBalanced_iff z hz).mp hb
    let point := DataEncode.bitstringEncode (List.ofFn p)
    let L := dyadicPointBitBudget exponent point
    let A := dyadicJetPrecision n accuracy
    let x := fun i => (p i : ℝ) / (2 : ℝ) ^ exponent
    let dirs := fun i : Fin d => (Pi.single i 1 : Fin d → ℝ)
    let JW := secondJet dirs (schubertIncidence u v w balance) x
    let JF := secondJet dirs (schubertCoords u v w balance) x
    let Jp := secondJet dirs (schubertBranchMarker u v w balance) x
    let W := fun (imag third : Bool) (component : ℕ) (i j : Fin n) =>
      (rationalWordValue (dyadicPointWorkingWidth third z A L)
        (dyadicEvaluationProgram imag third
          (dyadicEvaluationCode z exponent A point component i.val j.val)) : ℝ)
    let F := fun (component : ℕ) (i : Fin d) =>
      (rationalWordValue (dyadicMapWorkingWidth z A L)
        (dyadicCoordinateProgram
          (dyadicEvaluationCode z exponent A point component i.val 0)) : ℝ)
    let P := fun component : ℕ =>
      (rationalWordValue (dyadicMapWorkingWidth z A L)
        (dyadicMarkerProgram (dyadicEvaluationCode z exponent A point component 0 0)) : ℝ)
    let part := fun (imag third : Bool)
      (M : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) =>
      if imag then ((if third then M.2 else M.1) i j).im
      else ((if third then M.2 else M.1) i j).re
    let EW₀ := fun b : Bool × Bool × Fin n × Fin n =>
      W b.1 b.2.1 0 b.2.2.1 b.2.2.2 - part b.1 b.2.1 JW.value b.2.2.1 b.2.2.2
    let EW₁ := fun (i : Fin d) (b : Bool × Bool × Fin n × Fin n) =>
      W b.1 b.2.1 (i.val + 1) b.2.2.1 b.2.2.2 -
        part b.1 b.2.1 (JW.first i) b.2.2.1 b.2.2.2
    let EW₂ := fun (i j : Fin d) (b : Bool × Bool × Fin n × Fin n) =>
      W b.1 b.2.1 (1 + d + rowMajorIndex i.val j.val d) b.2.2.1 b.2.2.2 -
        part b.1 b.2.1 (JW.second i j) b.2.2.1 b.2.2.2
    let EF₀ := fun i : Fin d => F 0 i - JF.value i
    let EF₁ := fun i j : Fin d => F (i.val + 1) j - JF.first i j
    let EF₂ := fun i j k : Fin d => F (1 + d + rowMajorIndex i.val j.val d) k - JF.second i j k
    let Ep₀ := P 0 - Jp.value
    let Ep₁ := fun i : Fin d => P (i.val + 1) - Jp.first i
    let Ep₂ := fun i j : Fin d => P (1 + d + rowMajorIndex i.val j.val d) - Jp.second i j
    ⟨EW₀,
      fun q => EW₁ q.1 q.2,
      fun q => EW₂ q.1 q.2.1 q.2.2,
      EF₀,
      fun q => EF₁ q.1 q.2,
      fun q => EF₂ q.1 q.2.1 q.2.2,
      Ep₀,
      Ep₁,
      fun q => Ep₂ q.1 q.2⟩

/-- One Euclidean tensor bound for each value and derivative array. -/
def DyadicJetErrorArrays.TensorBounds {n d : ℕ} (E : DyadicJetErrorArrays n d) (err : ℝ) : Prop :=
  ‖WithLp.toLp 2 E.incidenceValue‖ ≤ err ∧
  ‖WithLp.toLp 2 E.incidenceFirst‖ ≤ err ∧
  ‖WithLp.toLp 2 E.incidenceSecond‖ ≤ err ∧
  ‖WithLp.toLp 2 E.coordinateValue‖ ≤ err ∧
  ‖WithLp.toLp 2 E.coordinateFirst‖ ≤ err ∧
  ‖WithLp.toLp 2 E.coordinateSecond‖ ≤ err ∧
  |E.distanceValue| ≤ err ∧
  ‖WithLp.toLp 2 E.distanceFirst‖ ≤ err ∧
  ‖WithLp.toLp 2 E.distanceSecond‖ ≤ err

/-- In the derivative arrays, contraction by unit directions gives the respective operator norms. -/
def DyadicJetErrorArrays.OperatorBounds {n d : ℕ} (E : DyadicJetErrorArrays n d) (err : ℝ) : Prop :=
  ∀ a b : Fin d → ℝ,
    ‖WithLp.toLp 2 (fun q => ∑ i, a i * E.incidenceFirst (i, q))‖ ≤ err * ‖WithLp.toLp 2 a‖ ∧
    ‖WithLp.toLp 2 (fun q => ∑ j, b j * (∑ i, a i * E.incidenceSecond (i, j, q)))‖ ≤
      err * ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ ∧
    ‖WithLp.toLp 2 (fun q => ∑ i, a i * E.coordinateFirst (i, q))‖ ≤ err * ‖WithLp.toLp 2 a‖ ∧
    ‖WithLp.toLp 2 (fun q => ∑ j, b j * (∑ i, a i * E.coordinateSecond (i, j, q)))‖ ≤
      err * ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖ ∧
    |∑ i, a i * E.distanceFirst i| ≤ err * ‖WithLp.toLp 2 a‖ ∧
    |∑ j, b j * (∑ i, a i * E.distanceSecond (i, j))| ≤ err * ‖WithLp.toLp 2 a‖ * ‖WithLp.toLp 2 b‖

private theorem DyadicJetErrorArrays.operatorBounds_of_tensorBounds {n d : ℕ}
    (E : DyadicJetErrorArrays n d) {err : ℝ} (h : E.TensorBounds err) : E.OperatorBounds err := by
  obtain ⟨_, hw1, hw2, _, hf1, hf2, _, hp1, hp2⟩ := h
  intro a b
  exact ⟨(euclidean_tensor_contract E.incidenceFirst a).trans
      (mul_le_mul_of_nonneg_right hw1 (norm_nonneg _)),
    (euclidean_tensor_contract₂ E.incidenceSecond a b).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw2 (norm_nonneg _)) (norm_nonneg _)),
    (euclidean_tensor_contract E.coordinateFirst a).trans
      (mul_le_mul_of_nonneg_right hf1 (norm_nonneg _)),
    (euclidean_tensor_contract₂ E.coordinateSecond a b).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf2 (norm_nonneg _)) (norm_nonneg _)),
    (euclidean_scalar_contract E.distanceFirst a).trans
      (mul_le_mul_of_nonneg_right hp1 (norm_nonneg _)),
    (euclidean_scalar_contract₂ E.distanceSecond a b).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp2 (norm_nonneg _)) (norm_nonneg _))⟩

/-- The dyadic data satisfy component and directional error bounds. -/
def dyadicJetErrors
    (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)
    (exponent accuracy : ℕ) (p : Fin (coordinateDimension (inputDimension z)) → ℤ) : Prop :=
  let err := ((2 : ℝ) ^ accuracy)⁻¹
  let E := dyadicJetErrorArrays z hz hb exponent accuracy p
  E.TensorBounds err ∧ E.OperatorBounds err

private theorem dyadicJetErrors_tensor_correct (z : List Bool) (hz : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (exponent accuracy : ℕ)
    (p : Fin (coordinateDimension (inputDimension z)) → ℤ) :
    (dyadicJetErrorArrays z hz hb exponent accuracy p).TensorBounds (((2 : ℝ) ^ accuracy)⁻¹) := by
  unfold DyadicJetErrorArrays.TensorBounds dyadicJetErrorArrays
  dsimp only
  have hw := dyadic_matrix_tensor_errors z hz hb exponent accuracy p
  have hf := dyadic_coordinate_tensor_errors z hz hb exponent accuracy p
  have hp := dyadic_marker_tensor_errors z hz hb exponent accuracy p
  exact ⟨hw.1, hw.2.1, hw.2.2, hf.1, hf.2.1, hf.2.2, hp.1, hp.2.1, hp.2.2⟩

private theorem dyadicJetErrors_correct (z : List Bool) (hz : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (exponent accuracy : ℕ)
    (p : Fin (coordinateDimension (inputDimension z)) → ℤ) :
    dyadicJetErrors z hz hb exponent accuracy p := by
  have h := dyadicJetErrors_tensor_correct z hz hb exponent accuracy p
  exact ⟨h, (dyadicJetErrorArrays z hz hb exponent accuracy p).operatorBounds_of_tensorBounds h⟩

/-- The executable rational queries are polynomial time and satisfy the full
first- and second-order approximation bounds. -/
theorem dyadicEvaluation_spec :
  (∀ imag third : Bool, dyadicEvaluationProgram imag third ∈ FP) ∧
  dyadicCoordinateProgram ∈ FP ∧ dyadicMarkerProgram ∈ FP ∧
  (∃ C k : ℕ, ∀ z : List Bool,
    (dyadicEvaluationProgram false false z).length +
      (dyadicEvaluationProgram false true z).length +
      (dyadicEvaluationProgram true false z).length +
      (dyadicEvaluationProgram true true z).length +
      (dyadicCoordinateProgram z).length + (dyadicMarkerProgram z).length ≤
        C * (z.length + 1) ^ k) ∧
  (∀ (triple : List Bool) (exponent accuracy : ℕ) (point : List Bool) (component row col : ℕ),
    (dyadicEvaluationCode triple exponent accuracy point component row col).length =
      2 * triple.length + 2 * exponent + 2 * accuracy + 2 * point.length +
        2 * component + 2 * row + col + 12) ∧
  (∀ (d : ℕ) (order : Fin 3) (u v : Fin d),
    finiteJetComponentCode d order u v < 1 + d + d * d) ∧
  (∀ n a : ℕ, dyadicJetPrecision n a = a + 4 * coordinateDimension n + 4 * n + 16) ∧
  (∀ (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)
    (exponent accuracy : ℕ) (p : Fin (coordinateDimension (inputDimension z)) → ℤ),
    dyadicJetErrors z hz hb exponent accuracy p) :=
  ⟨dyadicEvaluationProgram_mem_FP, dyadicCoordinateProgram_mem_FP,
    dyadicMarkerProgram_mem_FP, dyadicPrograms_output_power_bound, dyadicEvaluationCode_length,
    finiteJetComponentCode_lt, fun _ _ => rfl, dyadicJetErrors_correct⟩

end Sandwich
