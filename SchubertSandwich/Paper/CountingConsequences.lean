import SchubertSandwich.Paper.CommonWitnesses
import SchubertSandwich.Paper.RawSandwich
import SchubertSandwich.Paper.CountingVerifier
import SchubertSandwich.RelativizedClasses.Advice

/-! # Randomized counting and polynomial advice for Schubert -/

noncomputable section

namespace Sandwich

open Complexity RelativizedClasses CubeCovers
open scoped Classical

/-- The Boolean discrepancy test accepts exactly upper-only witnesses. -/
theorem rawGap_mem_FP : (fun z => [rawUpper z && !rawLower z]) ∈ FP := by
  have hnot : (fun z => [!rawLower z]) ∈ FP :=
    mem_FP_of_eq (notBitFn_mem_FP rawLower_mem_FP) (fun z => by rw [notBit_singleton])
  exact mem_FP_of_eq (andBitFn_mem_FP rawUpper_mem_FP hnot)
    (fun z => by rw [andBit_singleton])

/-- Accuracy two with a common polynomial seed gives randomized exact counting.
The discrepancy is the ordinary witness count of upper acceptance and lower rejection. -/
theorem bpCounting_spec :
    schubert ∈ BPSharpP ∧ gapCount rawLower rawUpper ∈ SharpP ∧
      ∀ y seed,
        gapCount rawLower rawUpper (pair y seed) =
          ((acceptedBits (fun bits => rawUpper (verifierCode y seed bits)) (rawWitnessLength y)) \
            (acceptedBits (fun bits => rawLower (verifierCode y seed bits))
              (rawWitnessLength y))).card := by
  refine ⟨?_, ?_, ?_⟩
  · apply mem_BPSharpP_of_seedCounts rawSeedLength_unary rawWitnessLength_unary
      (countingVerifier_mem_P rawLower_mem_FP)
    intro x
    have h : (3 / 4 : ℝ) = 1 - ((2 : ℝ) ^ (2 : ℕ))⁻¹ := by norm_num
    rw [h]
    exact lower_seed_success x 2
  · exact mem_SharpP_of_unary_length (rawWitnessLength_unary.comp pairFst_mem_FP)
      (countingVerifier_mem_P rawGap_mem_FP) (fun _ => rfl)
  · exact gapCount_eq_card_sdiff rawLower rawUpper

/-- Remark 5.8 uses accuracy one more than the input length to make both counts exact. -/
theorem adviceCounting_spec :
    schubert ∈ SharpPPoly ∧
      ∃ q : Polynomial ℕ, ∀ m : ℕ, ∃ seed : List Bool, seed.length = q.eval m ∧
        ∀ x : List Bool, x.length = m →
          let y := accuracyPair x (x.length + 1)
          let R := seed.take (rawSeedLength y)
          (binaryLowerWitnesses y R).card = schubert x ∧
            (binaryUpperWitnesses y R).card = schubert x := by
  have h := mem_SharpPPoly_of_goodSeeds rawSeedLength_unary rawWitnessLength_unary
    (countingVerifier_mem_P rawLower_mem_FP)
    (fun x => joint_seed_success x (x.length + 1)) (fun _ _ h => h.1)
  have lower (y R : List Bool) :
      countOnSeed (countingVerifier rawLower) rawWitnessLength y R =
        (binaryLowerWitnesses y R).card :=
    witnessCount_countingVerifier rawLower y R (rawWitnessLength y)
  have upper (y R : List Bool) :
      countOnSeed (countingVerifier rawUpper) rawWitnessLength y R =
        (binaryUpperWitnesses y R).card :=
    witnessCount_countingVerifier rawUpper y R (rawWitnessLength y)
  simpa only [lower, upper] using h

end Sandwich
