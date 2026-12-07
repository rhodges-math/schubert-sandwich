import SchubertSandwich.Paper.OneQueryRequest
import SchubertSandwich.Paper.CompressionCircuitFP
import SchubertSandwich.RangeAvoidance.UniformCombinedNP
import SchubertSandwich.RelativizedClasses.TranscriptSimulation

/-! # Exact Schubert counting with one NP query -/

noncomputable section

namespace Sandwich

open Complexity RangeAvoidance RelativizedClasses
open scoped Classical

private def refutationOracle : Language :=
  guardedQuery (combinedInvalidLanguage compressionCircuit compressionArity)

private theorem refutationOracle_mem_NP : refutationOracle ∈ NP :=
  guardedQuery_mem_NP (combinedInvalid_mem_polyExistsClass_P compressionCircuit_mem_FP
    compressionArity_unary)

private theorem oneQueryRecordLength_unary : UnaryFn oneQueryRecordLength :=
  UnaryFn.ite (nontrivialCode_fpPred.comp compressionContext_mem_FP)
    (combinedRecordLength_unary compressionArity_unary) (UnaryFn.const 0)

private theorem refutationOracle_rejects_bad_format : true :: pair [] [] ∈ refutationOracle := by
  rw [refutationOracle, guardedQuery_true, combinedInvalidLanguage_pair]
  intro h
  have hlength := h.length
  rw [combinedRecordLength_eq] at hlength
  simp only [List.length_nil] at hlength
  omega

private theorem unrefuted_iff (x record : List Bool) (hx : NontrivialCode (compressionContext x)) :
    oneQueryRequest (pair x record) ∉ refutationOracle ↔
      EncodedCombinedValid (uniformTransition compressionCircuit compressionArity x) record := by
  rw [oneQueryRequest_pair, ite_eq_left hx]
  split_ifs with hformat
  · rw [refutationOracle, guardedQuery_true, combinedInvalidLanguage_pair, not_not]
  · exact iff_of_false (fun h => h refutationOracle_rejects_bad_format) (fun h => hformat h.format)

private theorem unique_unrefuted (x : List Bool) :
    ∃! a : Fin (oneQueryRecordLength x) → Bool,
      oneQueryRequest (pair x (List.ofFn a)) ∉ refutationOracle := by
  by_cases hx : NontrivialCode (compressionContext x)
  · have hequiv (wire : List Bool) := unrefuted_iff x wire hx
    let C := uniformTransition compressionCircuit compressionArity x
    have hexact : ∃! wire, EncodedCombinedValid C wire := by
      simpa only [combinedInvalidLanguage_pair, not_not] using
        existsUnique_uniformRecord compressionCircuit compressionArity x (compressionArity_pos x)
    have hwidth : ∀ wire, EncodedCombinedValid C wire → wire.length = oneQueryRecordLength x := by
      intro wire hwire
      rw [oneQueryRecordLength, ite_eq_left hx]
      exact hwire.length
    have htyped := existsUnique_binary_record hexact hwidth
    simpa only [hequiv] using htyped
  · have hzero : oneQueryRecordLength x = 0 := ite_eq_right hx
    let a : Fin (oneQueryRecordLength x) → Bool := fun _ => false
    refine ⟨a, ?_, ?_⟩
    · change oneQueryRequest (pair x (List.ofFn a)) ∉ refutationOracle
      rw [oneQueryRequest_pair, ite_eq_right hx]
      exact guardedQuery_false _ []
    · intro b _
      funext i
      exact Fin.elim0 (i.cast hzero)

private theorem unrefuted_omits (x record : List Bool)
    (hq : oneQueryRequest (pair x record) ∉ refutationOracle)
    (hx : NontrivialCode (compressionContext x)) :
    let omitted := uniformOmittedOutput compressionArity (pair x record)
    omitted.length = compressionArity x + 1 ∧
      ∀ short : List Bool, short.length = compressionArity x →
        compressionCircuit (pair x short) ≠ omitted := by
  have hvalid := (unrefuted_iff x record hx).mp hq
  have hsize (input : List Bool) (word : List.Vector Bool (compressionArity input)) :
      (compressionCircuit (pair input word.val)).length = compressionArity input + 1 := by
    simpa only [pairFst_pair] using compressionCircuit_length (pair input word.val)
  have homit := uniformOmittedOutput_pair_omitted x record (hsize x) hvalid
  have hlength := uniformOmittedOutput_length compressionArity (pair x record)
  rw [pairFst_pair] at hlength
  refine ⟨hlength, ?_⟩
  intro short hshort
  exact homit ⟨short, hshort⟩

/-- Schubert is an exact polynomial witness count with a single query to an NP oracle. -/
theorem schubert_mem_SharpPRelOneQuery : ∃ oracle ∈ NP, schubert ∈ SharpPRelOneQuery oracle :=
  ⟨refutationOracle, refutationOracle_mem_NP,
    mem_SharpPRelOneQuery_of_omitted_seed oneQueryRecordLength_unary oneQueryRequest_mem_FP
      (uniformOmittedOutput_mem_FP compressionArity_unary) unique_unrefuted unrefuted_omits⟩

/-- If P equals NP, the deterministic simulation of that query gives an ordinary count. -/
theorem schubert_mem_SharpP_of_P_eq_NP (hcollapse : P = NP) : schubert ∈ SharpP := by
  obtain ⟨oracle, horacle, hcount⟩ := schubert_mem_SharpPRelOneQuery
  rw [← hcollapse] at horacle
  have hrelative := SharpPRelOneQuery_subset_SharpPRel oracle hcount
  simpa only [SharpPRel_eq_SharpP horacle] using hrelative

/-- The one-query theorem, including the implication from failure of ordinary counting. -/
theorem oracleCounting_spec :
    (∃ oracle ∈ NP, schubert ∈ SharpPRelOneQuery oracle) ∧
      (schubert ∉ SharpP → P ≠ NP) := by
  refine ⟨schubert_mem_SharpPRelOneQuery, ?_⟩
  intro hnot hcollapse
  exact hnot (schubert_mem_SharpP_of_P_eq_NP hcollapse)

end Sandwich
