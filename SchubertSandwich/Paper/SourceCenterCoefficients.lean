import SchubertSandwich.Paper.RationalCoefficientAssembly
import SchubertSandwich.Paper.InputStreamProduct
import SchubertSandwich.Paper.EvaluationMargins

/-! # The source-center coefficient tables

Each table reads the certified parsed stream at the required framed realified
entry. Value and Jacobian columns use component zero and component `column+1`.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence DyadicEvaluation CubeCovers

/-- The odd center numerator, with a fixed fitting default beyond the source dimension. -/
def cubeCenterInputNumerator (n p : ℕ) (index : CubeIndex n p) (k : ℕ) : ℤ :=
  if hk : k < coordinateDimension n then 2 * ((index ⟨k, hk⟩).val : ℤ) + 1 else 1

/-- The integer scalar at a natural component, row and column query. -/
def cubeCenterEntryNumerator (imag third : Bool) (z : List Bool)
    (p : ℕ) (index : CubeIndex (inputDimension z) p) (component : ℕ)
    (i j : ℕ) : ℤ :=
  inputStreamNumerator third z (coordinateDimension (inputDimension z))
    (natJetIndex (2 * inputDimension z) component
      ((if imag then inputDimension z else 0) + inputRhoRow z i) j)
    (cubeEvaluationPrecision (inputDimension z) p)
    (cubeCenterInputNumerator (inputDimension z) p index)
    (fun _ => 2 ^ (p + 1))

/-- Scalar numerator queries at the selected witness subdivision. -/
abbrev sourceCenterEntryNumerator (imag third : Bool) (z : List Bool)
    (s : ℕ) (index : SourceIndex (inputDimension z) s) (component i j : ℕ) : ℤ :=
  cubeCenterEntryNumerator imag third z (sourcePrecision (inputDimension z) s) index component i j

/-- One parsed-stream scalar at the reversed permutation-frame row. -/
def cubeCenterEntry (imag third : Bool) (z : List Bool)
    (p : ℕ) (index : CubeIndex (inputDimension z) p) (component : ℕ)
    (i j : Fin (inputDimension z)) : ℚ :=
  (cubeCenterEntryNumerator imag third z p index component i.val j.val : ℚ) /
    (2 : ℚ) ^ (cubeEvaluationPrecision (inputDimension z) p + 1)

/-- The canonical record assembled from the value and first-derivative outputs. -/
def cubeCenterCoefficientData (z : List Bool)
    (p : ℕ) (index : CubeIndex (inputDimension z) p) :
    RationalAffineData (coordinateDimension (inputDimension z)) :=
  rationalCoefficientData
    (fun b i j => cubeCenterEntry false (decide (b.val ≠ 0)) z p index 0 i j)
    (fun b i j => cubeCenterEntry true (decide (b.val ≠ 0)) z p index 0 i j)
    (fun col b i j => cubeCenterEntry false (decide (b.val ≠ 0)) z p index (col.val + 1) i j)
    (fun col b i j => cubeCenterEntry true (decide (b.val ≠ 0)) z p index (col.val + 1) i j)

/-- Witness predicates and the decoder use the same computed coefficient record. -/
def sourceCenterCoefficientData (z : List Bool)
    (s : ℕ) (index : SourceIndex (inputDimension z) s) :
    RationalAffineData (coordinateDimension (inputDimension z)) :=
  cubeCenterCoefficientData z (sourcePrecision (inputDimension z) s) index

/-- Valid raw framing is exactly the prescribed reversed permutation-frame entry. -/
theorem cubeCenterEntry_valid (imag third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) (p : ℕ) (index : CubeIndex (inputDimension z) p)
    (component : ℕ) (i j : Fin (inputDimension z)) :
    cubeCenterEntry imag third z p index component i j =
      (inputStreamNumerator third z (coordinateDimension (inputDimension z))
        (natJetIndex (2 * inputDimension z) component
          (finProdFinEquiv ((if imag then 1 else 0 : Fin 2),
            Fin.revPerm (inputPermutation 0 z h i))).val
          (finProdFinEquiv ((0 : Fin 2), j)).val)
        (cubeEvaluationPrecision (inputDimension z) p)
        (cubeCenterInputNumerator (inputDimension z) p index)
        (fun _ => 2 ^ (p + 1)) : ℚ) /
          (2 : ℚ) ^ (cubeEvaluationPrecision (inputDimension z) p + 1) := by
  unfold cubeCenterEntry cubeCenterEntryNumerator
  rw [inputRhoRow_eq_rev z h i]
  cases imag <;> simp [finProdFinEquiv, Nat.add_comm]

/-- Every center-input query meets the scalar evaluator's bit budget. -/
theorem cubeCenterInputNumerator_bound (n p : ℕ) (index : CubeIndex n p) (k : ℕ) :
    |cubeCenterInputNumerator n p index k| ≤ (2 : ℤ) ^ (p + 1) := by
  unfold cubeCenterInputNumerator
  split_ifs with hk
  · rw [abs_of_nonneg (by positivity), pow_succ]
    have hi : ((index ⟨k, hk⟩).val : ℤ) < (2 : ℤ) ^ p := by
      exact_mod_cast (index ⟨k, hk⟩).isLt
    omega
  · simpa only [abs_one] using (one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2))

/-- Every in-range rational input is the corresponding dyadic center coordinate. -/
theorem cubeCenterInputNumerator_fraction (n p : ℕ) (index : CubeIndex n p)
    (i : Fin (coordinateDimension n)) :
    (cubeCenterInputNumerator n p index i.val : ℚ) /
        ((2 ^ (p + 1) : ℕ) : ℚ) = dyadicCubeCenter n p index i := by
  rw [cubeCenterInputNumerator, dite_eq_left i.isLt, dyadicCubeCenter]
  push_cast
  rw [pow_succ]
  field_simp

end Sandwich
