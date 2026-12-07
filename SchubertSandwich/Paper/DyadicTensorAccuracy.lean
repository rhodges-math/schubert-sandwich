import SchubertSandwich.Paper.DyadicPointAccuracy
import SchubertSandwich.Paper.DyadicNormBudgets
import SchubertSandwich.Paper.DyadicMapAccuracy
import SchubertSandwich.CompactIncidence.SchubertJetFormulas

/-! # Full Euclidean tensor accuracy of the dyadic programs

Every value, Jacobian and Hessian table is estimated in its complete Euclidean
norm. The computed precision guard absorbs all output and source coordinates.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence RationalRotations DyadicEvaluation Complexity
open scoped Matrix.Norms.Frobenius

attribute [local irreducible] inputDimension inputWordLength inputWordLabel inputOccurrenceCount
  inputRhoRow dyadicPointEntryWords dyadicEvaluationProgram

/-- All real and imaginary entries of both matrix jets have complete Euclidean
value, Jacobian and Hessian error at most the requested dyadic tolerance. -/
theorem dyadic_matrix_tensor_errors (z : List Bool) (hz : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (exponent accuracy : ℕ)
    (p : Fin (coordinateDimension (inputDimension z)) → ℤ) :
    let n := inputDimension z
    let d := coordinateDimension n
    let point := DataEncode.bitstringEncode (List.ofFn p)
    let L := dyadicPointBitBudget exponent point
    let A := dyadicJetPrecision n accuracy
    let x := fun i => (p i : ℝ) / (2 : ℝ) ^ exponent
    let JW := secondJet (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ))
      (schubertIncidence (inputPermutation 0 z hz) (inputPermutation 1 z hz)
        (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)) x
    let W := fun (imag third : Bool) (component : ℕ) (i j : Fin n) =>
      (rationalWordValue (dyadicPointWorkingWidth third z A L)
        (dyadicEvaluationProgram imag third
          (dyadicEvaluationCode z exponent A point component i.val j.val)) : ℝ)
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
    let ε := ((2 : ℝ) ^ accuracy)⁻¹
    ‖WithLp.toLp 2 EW₀‖ ≤ ε ∧
    ‖WithLp.toLp 2 (fun q : Fin d × Bool × Bool × Fin n × Fin n => EW₁ q.1 q.2)‖ ≤ ε ∧
    ‖WithLp.toLp 2 (fun q : Fin d × Fin d × Bool × Bool × Fin n × Fin n =>
      EW₂ q.1 q.2.1 q.2.2)‖ ≤ ε := by
  dsimp only
  let n := inputDimension z
  let d := coordinateDimension n
  let point := DataEncode.bitstringEncode (List.ofFn p)
  let L := dyadicPointBitBudget exponent point
  let A := dyadicJetPrecision n accuracy
  let x := fun i => (p i : ℝ) / (2 : ℝ) ^ exponent
  let dirs : Fin d → Fin d → ℝ := fun i => Pi.single i 1
  let JW := secondJet dirs (schubertIncidence (inputPermutation 0 z hz)
    (inputPermutation 1 z hz) (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)) x
  let W := fun (imag third : Bool) (component : ℕ) (i j : Fin n) =>
    (rationalWordValue (dyadicPointWorkingWidth third z A L)
      (dyadicEvaluationProgram imag third
        (dyadicEvaluationCode z exponent A point component i.val j.val)) : ℝ)
  let part := fun (imag third : Bool)
    (M : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) =>
    if imag then ((if third then M.2 else M.1) i j).im
    else ((if third then M.2 else M.1) i j).re
  let C := (4 * (n : ℝ) + 2) * ((2 : ℝ) ^ A)⁻¹
  have hentry (imag third : Bool) (order : Fin 3) (u v : Fin d) (i j : Fin n) :
      |W imag third (finiteJetComponentCode d order u v) i j -
        part imag third (jetComponent JW order u v) i j| ≤ C := by
    have hs := dyadicPointEntryWords_error imag third z hz hb exponent A p order u v i j
    dsimp only at hs
    rw [← dyadicEvaluationProgram_code imag third z exponent A point
      (finiteJetComponentCode d order u v) i.val j.val] at hs
    rw [jetComponent_schubertIncidence_entry (inputPermutation 0 z hz)
      (inputPermutation 1 z hz) (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)
      dirs x third i j order u v] at hs
    change |W imag third (finiteJetComponentCode d order u v) i j -
      part imag third (jetComponent JW order u v) i j| < ((2 : ℝ) ^ A)⁻¹ at hs
    apply hs.le.trans
    dsimp only [C]
    have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ A)⁻¹ := by positivity
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · apply dyadic_full_tensor_error n accuracy
    · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      convert dyadic_matrix_tensor_card_bound n 0 (by decide) using 1; ring
    · intro b
      have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le b.2.2.1.val) b.2.2.1.isLt
      have hd : 0 < d := by dsimp only [d, coordinateDimension]; positivity
      let zero : Fin d := ⟨0, hd⟩
      simpa only [finiteJetComponentCode, Fin.val_zero, jetComponent, ite_true] using
        hentry b.1 b.2.1 0 zero zero b.2.2.1 b.2.2.2
  · apply dyadic_full_tensor_error n accuracy
    · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      convert dyadic_matrix_tensor_card_bound n 1 (by decide) using 1; ring
    · intro b
      simpa [finiteJetComponentCode, jetComponent] using
        hentry b.2.1 b.2.2.1 1 b.1 b.1 b.2.2.2.1 b.2.2.2.2
  · apply dyadic_full_tensor_error n accuracy
    · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      convert dyadic_matrix_tensor_card_bound n 2 (by decide) using 1; ring
    · intro b
      simpa [finiteJetComponentCode, jetComponent] using
        hentry b.2.2.1 b.2.2.2.1 2 b.1 b.2.1 b.2.2.2.2.1 b.2.2.2.2.2

/-- The target-coordinate value, Jacobian and Hessian tables have complete
Euclidean errors at most the requested dyadic tolerance. -/
theorem dyadic_coordinate_tensor_errors (z : List Bool) (hz : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (exponent accuracy : ℕ)
    (p : Fin (coordinateDimension (inputDimension z)) → ℤ) :
    let n := inputDimension z
    let d := coordinateDimension n
    let point := DataEncode.bitstringEncode (List.ofFn p)
    let L := dyadicPointBitBudget exponent point
    let A := dyadicJetPrecision n accuracy
    let x := fun i => (p i : ℝ) / (2 : ℝ) ^ exponent
    let JF := secondJet (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ))
      (schubertCoords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
        (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)) x
    let F := fun (component : ℕ) (i : Fin d) =>
      (rationalWordValue (dyadicMapWorkingWidth z A L)
        (dyadicCoordinateProgram
          (dyadicEvaluationCode z exponent A point component i.val 0)) : ℝ)
    let EF₀ := fun i : Fin d => F 0 i - JF.value i
    let EF₁ := fun i j : Fin d => F (i.val + 1) j - JF.first i j
    let EF₂ := fun i j k : Fin d => F (1 + d + rowMajorIndex i.val j.val d) k - JF.second i j k
    let ε := ((2 : ℝ) ^ accuracy)⁻¹
    ‖WithLp.toLp 2 EF₀‖ ≤ ε ∧
    ‖WithLp.toLp 2 (fun q : Fin d × Fin d => EF₁ q.1 q.2)‖ ≤ ε ∧
    ‖WithLp.toLp 2 (fun q : Fin d × Fin d × Fin d => EF₂ q.1 q.2.1 q.2.2)‖ ≤ ε := by
  dsimp only
  let n := inputDimension z
  let d := coordinateDimension n
  let point := DataEncode.bitstringEncode (List.ofFn p)
  let L := dyadicPointBitBudget exponent point
  let A := dyadicJetPrecision n accuracy
  let x := fun i => (p i : ℝ) / (2 : ℝ) ^ exponent
  let JF := secondJet (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ))
    (schubertCoords (inputPermutation 0 z hz) (inputPermutation 1 z hz)
      (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)) x
  let F := fun (component : ℕ) (i : Fin d) =>
    (rationalWordValue (dyadicMapWorkingWidth z A L)
      (dyadicCoordinateProgram
        (dyadicEvaluationCode z exponent A point component i.val 0)) : ℝ)
  let C := (4 * (n : ℝ) + 2) * ((2 : ℝ) ^ A)⁻¹
  have hentry (order : Fin 3) (u v row : Fin d) :
      |F (finiteJetComponentCode d order u v) row -
        jetComponent JF order u v row| ≤ C := by
    have hs := dyadicCoordinateWords_error z hz hb exponent A p order u v row
    rw [← dyadicCoordinateProgram_code z exponent A point
      (finiteJetComponentCode d order u v) row.val 0] at hs
    change |F (finiteJetComponentCode d order u v) row -
      jetComponent JF order u v row| ≤ ((2 : ℝ) ^ A)⁻¹ at hs
    apply hs.trans
    dsimp only [C]
    have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ A)⁻¹ := by positivity
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · apply dyadic_full_tensor_error n accuracy
    · simpa only [Fintype.card_fin, pow_one] using
        dyadic_real_tensor_card_bound n 1 (by decide)
    · intro i
      simpa [finiteJetComponentCode, jetComponent] using hentry 0 i i i
  · apply dyadic_full_tensor_error n accuracy
    · simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
        dyadic_real_tensor_card_bound n 2 (by decide)
    · intro b
      simpa [finiteJetComponentCode, jetComponent] using hentry 1 b.1 b.1 b.2
  · apply dyadic_full_tensor_error n accuracy
    · simp only [Fintype.card_prod, Fintype.card_fin]
      convert dyadic_real_tensor_card_bound n 3 (by decide) using 1; ring
    · intro b
      simpa [finiteJetComponentCode, jetComponent] using hentry 2 b.1 b.2.1 b.2.2

/-- The marker value and its complete gradient and Hessian tables have Euclidean
errors at most the requested tolerance, including the zero-dimensional source. -/
theorem dyadic_marker_tensor_errors (z : List Bool) (hz : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (exponent accuracy : ℕ)
    (p : Fin (coordinateDimension (inputDimension z)) → ℤ) :
    let n := inputDimension z
    let d := coordinateDimension n
    let point := DataEncode.bitstringEncode (List.ofFn p)
    let L := dyadicPointBitBudget exponent point
    let A := dyadicJetPrecision n accuracy
    let x := fun i => (p i : ℝ) / (2 : ℝ) ^ exponent
    let Jp := secondJet (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ))
      (schubertBranchMarker (inputPermutation 0 z hz) (inputPermutation 1 z hz)
        (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)) x
    let P := fun component : ℕ =>
      (rationalWordValue (dyadicMapWorkingWidth z A L)
        (dyadicMarkerProgram (dyadicEvaluationCode z exponent A point component 0 0)) : ℝ)
    let Ep₀ := P 0 - Jp.value
    let Ep₁ := fun i : Fin d => P (i.val + 1) - Jp.first i
    let Ep₂ := fun i j : Fin d => P (1 + d + rowMajorIndex i.val j.val d) - Jp.second i j
    let ε := ((2 : ℝ) ^ accuracy)⁻¹
    |Ep₀| ≤ ε ∧ ‖WithLp.toLp 2 Ep₁‖ ≤ ε ∧
    ‖WithLp.toLp 2 (fun q : Fin d × Fin d => Ep₂ q.1 q.2)‖ ≤ ε := by
  dsimp only
  let n := inputDimension z
  let d := coordinateDimension n
  let point := DataEncode.bitstringEncode (List.ofFn p)
  let L := dyadicPointBitBudget exponent point
  let A := dyadicJetPrecision n accuracy
  let x := fun i => (p i : ℝ) / (2 : ℝ) ^ exponent
  let Jp := secondJet (fun i : Fin d => (Pi.single i 1 : Fin d → ℝ))
    (schubertBranchMarker (inputPermutation 0 z hz) (inputPermutation 1 z hz)
      (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)) x
  let P := fun component : ℕ =>
    (rationalWordValue (dyadicMapWorkingWidth z A L)
      (dyadicMarkerProgram (dyadicEvaluationCode z exponent A point component 0 0)) : ℝ)
  let C := (4 * (n : ℝ) + 2) * ((2 : ℝ) ^ A)⁻¹
  have hentry (order : Fin 3) (u v : Fin d) :
      |P (finiteJetComponentCode d order u v) - jetComponent Jp order u v| ≤ C := by
    have hs := dyadicMarkerWords_error z hz hb exponent A p order u v
    rw [← dyadicMarkerProgram_code z exponent A point
      (finiteJetComponentCode d order u v) 0 0] at hs
    change |P (finiteJetComponentCode d order u v) - jetComponent Jp order u v| ≤
      (4 * (n : ℝ)) * ((2 : ℝ) ^ A)⁻¹ at hs
    apply hs.trans
    dsimp only [C]
    have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ A)⁻¹ := by positivity
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · apply dyadic_scalar_error n accuracy
    have hs := dyadicMarkerWords_value_error z hz hb exponent A p
    rw [← dyadicMarkerProgram_code z exponent A point 0 0 0] at hs
    change |P 0 - Jp.value| ≤ (4 * (n : ℝ)) * ((2 : ℝ) ^ A)⁻¹ at hs
    apply hs.trans
    have hnonneg : (0 : ℝ) ≤ ((2 : ℝ) ^ A)⁻¹ := by positivity
    nlinarith
  · apply dyadic_full_tensor_error n accuracy
    · simpa only [Fintype.card_fin, pow_one] using
        dyadic_real_tensor_card_bound n 1 (by decide)
    · intro i
      simpa [finiteJetComponentCode, jetComponent] using hentry 1 i i
  · apply dyadic_full_tensor_error n accuracy
    · simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
        dyadic_real_tensor_card_bound n 2 (by decide)
    · intro b
      simpa [finiteJetComponentCode, jetComponent] using hentry 2 b.1 b.2

end Sandwich
