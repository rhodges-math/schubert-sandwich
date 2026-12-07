import SchubertSandwich.Paper.CompressionCircuitFP
import SchubertSandwich.Paper.CompressionRange
import SchubertSandwich.Paper.DiscrepancyLengths

/-! # Polynomial uniform descriptions of all discrepancy pairs

The same decoder serves every balanced permutation triple of a prescribed rank. Its
description includes the complete common witness, saves the requested number of bits,
and has polynomial length in the rank and unary accuracy.
-/

namespace Sandwich

open Complexity

/-- The uniform decoder has the stated lengths, saving, pair coverage and polynomial bounds. -/
theorem discrepancyEncoding_spec :
    discrepancyDecoder ∈ FP ∧
      (∀ n s : ℕ, 2 ≤ n → 1 ≤ s →
        shortSeedBits n (sourcePrecision n s) + s ≤ seedLength n s ∧
        (∀ description : List Bool,
          description.length = seedLength n s - s →
          (pairFst (discrepancyDecoder (descriptionCode n s description))).length =
              seedLength n s ∧
            (pairSnd (discrepancyDecoder (descriptionCode n s description))).length =
              witnessLength n s) ∧
        ∀ input seed witness : List Bool, NontrivialCode input →
          inputRank input = n → inputAccuracy input = s →
          seed.length = seedLength n s → witness.length = witnessLength n s →
          rawUpper (verifierCode input seed witness) = true →
          rawLower (verifierCode input seed witness) = false →
          ∃ description : List Bool,
            description.length = seedLength n s - s ∧
            discrepancyDecoder (descriptionCode n s description) = pair seed witness) ∧
      ∃ C exponent : ℕ, ∀ n s : ℕ,
        sourcePrecision n s + shortSeedBits n (sourcePrecision n s) +
          seedLength n s + witnessLength n s ≤ C * (n + s + 1) ^ exponent := by
  refine ⟨discrepancyDecoder_mem_FP, ?_, discrepancyParameters_power_bound⟩
  intro n s hn _
  refine ⟨shortSeedBits_saving (by omega) s, ?_, ?_⟩
  · intro description _
    simpa only [decoderRank_descriptionCode, decoderAccuracy_descriptionCode] using
      discrepancyDecoder_lengths (descriptionCode n s description)
  · intro input seed witness hy hrank haccuracy hseed hwitness hupper hlower
    subst n
    subst s
    have hz := validVerifier_code input seed witness
      (hseed.trans (rawSeedLength_of_nontrivial hy).symm)
      (hwitness.trans (rawWitnessLength_of_nontrivial hy).symm)
    have hmain : NontrivialCode (verifierData (verifierCode input seed witness)) := by
      simpa only [verifierInput_verifierCode] using hy
    simpa only [verifierInput_verifierCode, verifierSeed_verifierCode, verifierWitness_verifierCode]
      using discrepancyDecoder_hits_exact _ hz hmain hupper hlower

end Sandwich
