import SchubertSandwich.Paper.CountingConsequences
import SchubertSandwich.Paper.CommonWitnesses
import SchubertSandwich.Encodings.UnaryBounds

/-! # Uniform polynomial-time Schubert sandwich -/

namespace Sandwich

open Encodings CubeCovers Complexity RelativizedClasses
open scoped Classical BigOperators

/-- Common witnesses give the pointwise bounds and the prescribed finite-seed discrepancy. -/
theorem sandwich :
  schubert ∈ BPSharpP ∧
  {code | acceptLower (pairFst (pairFst code)) (pairSnd (pairFst code)) (pairSnd code) = true} ∈ P ∧
  {code | acceptUpper (pairFst (pairFst code)) (pairSnd (pairFst code)) (pairSnd code) = true} ∈ P ∧
  UnaryFn rawSeedLength ∧ UnaryFn rawWitnessLength ∧
  (∃ C k : ℕ, ∀ y : List Bool,
    rawSeedLength y + rawWitnessLength y ≤ C * (y.length + 1) ^ k) ∧
  ∀ (x : List Bool) (s : ℕ), 1 ≤ s →
    let y := accuracyPair x s
    let m := rawSeedLength y
    let low := fun seed : Fin m → Bool => binaryLowerWitnesses y (List.ofFn seed)
    let up := fun seed : Fin m → Bool => binaryUpperWitnesses y (List.ofFn seed)
    (∀ seed, low seed ⊆ up seed ∧ (low seed).card ≤ schubert x ∧
      schubert x ≤ (up seed).card) ∧
    (∑ seed : Fin m → Bool, ((up seed \ low seed).card : ℝ)) / (2 : ℝ) ^ m ≤
      ((2 : ℝ) ^ s)⁻¹ ∧
    1 - ((2 : ℝ) ^ s)⁻¹ ≤
      (((Finset.univ : Finset (Fin m → Bool)).filter (fun seed =>
        (low seed).card = schubert x ∧ (up seed).card = schubert x)).card : ℝ) /
        (2 : ℝ) ^ m := by
  refine ⟨bpCounting_spec.1, acceptLower_mem_P, acceptUpper_mem_P,
    rawSeedLength_unary, rawWitnessLength_unary,
    unaryFn_sum_power_bound rawSeedLength_unary rawWitnessLength_unary, ?_⟩
  intro x s _hs
  have h := raw_sandwich_counts (accuracyPair x s)
  dsimp only at h ⊢
  unfold binaryLowerWitnesses binaryUpperWitnesses acceptLower acceptUpper
  simpa only [wireCoefficient_accuracyPair, inputAccuracy_accuracyPair] using h

end Sandwich
