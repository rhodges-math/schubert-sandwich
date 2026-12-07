import SchubertSandwich.Paper.VerifierEncoding
import SchubertSandwich.CubeCovers.BitCounts

/-! # Reading the verifier as a polynomial counting language -/

noncomputable section

namespace Sandwich

open Complexity LinearProgramming RelativizedClasses CubeCovers
open scoped Classical

/-- A counting input pairs an accuracy input and a seed, then pairs the result with a witness. -/
def countingVerifier (accept : List Bool → Bool) : Language :=
  {z | accept (verifierCode (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z)) = true}

/-- Reassociating the paired fields of a polynomial-time Boolean verifier preserves class P. -/
theorem countingVerifier_mem_P {accept : List Bool → Bool}
    (h : (fun z => [accept z]) ∈ FP) : countingVerifier accept ∈ P := by
  have hwire := mem_FP_pair
    (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (mem_FP_pair (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP)
  exact mem_P_of_fpPred ⟨fun z =>
    accept (verifierCode (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z)),
    mem_FP_comp hwire h, fun _ => Iff.rfl⟩

/-- The counting language and the raw predicate count the identical accepted strings. -/
theorem witnessCount_countingVerifier (accept : List Bool → Bool) (x seed : List Bool)
    (m : ℕ) :
    witnessCount (countingVerifier accept) m (pair x seed) =
      (acceptedBits (fun witness => accept (verifierCode x seed witness)) m).card := by
  unfold witnessCount
  congr 1
  ext witness
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, countingVerifier,
    Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair, mem_acceptedBits]

/-- Count the witnesses accepted only by the upper verifier at the given input and seed. -/
def gapCount (lower upper : List Bool → Bool) (z : List Bool) : ℕ :=
  witnessCount (countingVerifier (fun bits => upper bits && !lower bits))
    (rawWitnessLength (pairFst z)) z

/-- At each accuracy input and seed the discrepancy counts the witness difference. -/
theorem gapCount_eq_card_sdiff (lower upper : List Bool → Bool) (y seed : List Bool) :
    gapCount lower upper (pair y seed) =
      ((acceptedBits (fun bits => upper (verifierCode y seed bits)) (rawWitnessLength y)) \
        (acceptedBits (fun bits => lower (verifierCode y seed bits))
          (rawWitnessLength y))).card := by
  simp only [gapCount, pairFst_pair, witnessCount_countingVerifier, acceptedBits_gap]

end Sandwich
