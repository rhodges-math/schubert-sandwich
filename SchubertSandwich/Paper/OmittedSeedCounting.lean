import SchubertSandwich.Paper.CompressionRange
import SchubertSandwich.Paper.ExactSeedCount
import SchubertSandwich.Paper.CommonWitnesses
import SchubertSandwich.RelativizedClasses.UniqueRecordCounting

/-! # One refutation query followed by the lower verifier

On a geometric input, an omitted compression output has no discrepancy witness.
The short branches use the empty seed and the original one-bit witness field.
-/

noncomputable section

namespace Sandwich

open Complexity CubeCovers RelativizedClasses
open scoped Classical

/-- Read the omitted seed on the geometric branch and the empty seed otherwise. -/
def verifiedCompressionSeed (omitted : List Bool → List Bool) (code : List Bool) : List Bool :=
  if NontrivialCode (compressionContext (pairFst code)) then omitted code else []

private theorem verifiedCompressionSeed_mem_FP {omitted : List Bool → List Bool}
    (h : omitted ∈ FP) : verifiedCompressionSeed omitted ∈ FP :=
  (nontrivialCode_fpPred.comp (mem_FP_comp pairFst_mem_FP compressionContext_mem_FP)).ite_mem_FP h
    (constFn_mem_FP [])

/-- A seed outside the compression range gives the exact lower and upper witness counts. -/
theorem exact_counts_of_omitted_seed (x seed : List Bool)
    (hx : NontrivialCode (compressionContext x))
    (hseed : seed.length = compressionArity x + 1)
    (homitted : ∀ short : List Bool, short.length = compressionArity x →
      compressionCircuit (pair x short) ≠ seed) :
    (binaryLowerWitnesses (compressionContext x) seed).card = schubert x ∧
    (binaryUpperWitnesses (compressionContext x) seed).card = schubert x := by
  have hs := hseed.trans (compressionArity_succ hx)
  exact exact_counts_of_no_discrepancy x _ seed hs (fun witness hw hu => by
    by_contra hl
    obtain ⟨short, hshort, heq⟩ := compressionCircuit_hits_bad_seed x seed witness hx hs hw hu
      (Bool.eq_false_iff.mpr hl)
    exact homitted short hshort heq)

/-- The trivial triangle conditions are checked with the original one-bit witness field. -/
theorem exact_count_of_empty_seed (x : List Bool) (hx : ¬NontrivialCode (compressionContext x)) :
    (binaryLowerWitnesses (compressionContext x) []).card = schubert x := by
  have hs : ([] : List Bool).length = rawSeedLength (compressionContext x) :=
    (rawLengths_of_not_nontrivial hx).1.symm
  exact (exact_counts_of_no_discrepancy x _ [] hs
    (fun witness => no_discrepancy_of_short (compressionContext x) [] witness hx hs)).1

private def recordLowerVerifier (omitted : List Bool → List Bool) (code : List Bool) : Bool :=
  acceptLower (compressionContext (pairFst code))
    (verifiedCompressionSeed omitted (pair (pairFst code) (pairFst (pairSnd code))))
    (pairSnd (pairSnd code))

private theorem recordLowerVerifier_mem_FP {omitted : List Bool → List Bool} (h : omitted ∈ FP) :
    (fun code => [recordLowerVerifier omitted code]) ∈ FP := by
  have hx := mem_FP_comp pairFst_mem_FP compressionContext_mem_FP
  have hr := mem_FP_pair pairFst_mem_FP (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)
  have hseed := mem_FP_comp hr (verifiedCompressionSeed_mem_FP h)
  have hw := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  exact mem_FP_comp (mem_FP_pair hx (mem_FP_pair hseed hw)) rawLower_mem_FP

/-- A unique unrefuted record that yields an omitted seed realizes the exact one-query count. -/
theorem mem_SharpPRelOneQuery_of_omitted_seed {oracle : Language}
    {recordLength : List Bool → ℕ} (hr : UnaryFn recordLength)
    {query omitted : List Bool → List Bool} (hq : query ∈ FP) (ho : omitted ∈ FP)
    (hunique : ∀ x, ∃! a : Fin (recordLength x) → Bool, query (pair x (List.ofFn a)) ∉ oracle)
    (homitted : ∀ x record, query (pair x record) ∉ oracle → NontrivialCode (compressionContext x) →
      (omitted (pair x record)).length = compressionArity x + 1 ∧
      ∀ short : List Bool, short.length = compressionArity x →
        compressionCircuit (pair x short) ≠ omitted (pair x record)) :
    schubert ∈ SharpPRelOneQuery oracle := by
  apply mem_SharpPRelOneQuery_of_record hr (rawWitnessLength_unary.comp compressionContext_mem_FP)
    hq (recordLowerVerifier_mem_FP ho) hunique
  intro x a ha
  simp only [recordLowerVerifier, pairFst_pair, pairSnd_pair, verifiedCompressionSeed]
  by_cases hx : NontrivialCode (compressionContext x)
  · rw [ite_eq_left hx]
    have h := homitted x (List.ofFn a) ha hx
    exact (exact_counts_of_omitted_seed x (omitted (pair x (List.ofFn a))) hx h.1 h.2).1.symm
  · rw [ite_eq_right hx]
    exact (exact_count_of_empty_seed x hx).symm

end Sandwich
