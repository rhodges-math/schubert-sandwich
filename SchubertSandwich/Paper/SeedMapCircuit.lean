import SchubertSandwich.Paper.CompressionCircuitFP
import SchubertSandwich.Permanents.CircuitCookLevinVerifierFP

/-! # The rank-indexed seed map and its Boolean circuit -/

noncomputable section

namespace Sandwich

open Complexity Complexity.SAT LinearProgramming Permanents RelativizedClasses

attribute [local irreducible] discrepancyDecoder descriptionCode

private theorem seedMap_mem_FP {rank : List Bool → ℕ} {description : List Bool → List Bool}
    (hrank : UnaryFn rank) (hdescription : description ∈ FP) :
    (fun code => seedMap (rank code) (description code)) ∈ FP := by
  have hcall := descriptionCode_mem_FP hrank (UnaryFn.const 1) hdescription
  exact mem_FP_of_eq (mem_FP_comp (mem_FP_comp hcall discrepancyDecoder_mem_FP) pairFst_mem_FP)
    (fun _ => rfl)

private def seedOutputLanguage : Language :=
  {code | (seedMap (pairFst (pairFst code)).length (pairSnd code))[
    (pairSnd (pairFst code)).length]?.getD false = true}

private theorem seedOutputLanguage_mem_P : seedOutputLanguage ∈ P := by
  apply mem_P_of_fpPred
  have hrank := UnaryFn.length (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
  have hindex := UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  exact FPPred.of_flag (getBit_mem_FP (seedMap_mem_FP hrank pairSnd_mem_FP) hindex)

/-- Given the rank in unary, print the ordered gates and output wire for every output bit.
The circuits share their external input bits and each owns its internal gate variables.
Each gate is written by its Boolean equations, followed by the designated output literal. -/
theorem seedMap_circuit :
    ∃ circuit : List Bool → ℕ → BooleanCircuit,
      (fun rank =>
        (List.range (seedLength rank.length 1)).flatMap
          fun i => delimit ((circuit rank i).cnf.encode)) ∈ FP ∧
      (∀ rank i, (circuit rank i).inputs = seedLength rank.length 1 - 1) ∧
      ∀ rank description, description.length = seedLength rank.length 1 - 1 →
        (List.range (seedLength rank.length 1)).map
          (fun i => (circuit rank i).eval description) = seedMap rank.length description := by
  obtain ⟨machine, budget, hmachine, _⟩ := exists_singleTape_verifier seedOutputLanguage_mem_P
  let circuit rank i := verifierCircuitFor machine budget
    (pair rank (List.replicate i true)) (seedLength rank.length 1 - 1)
  have hwidth := seedLength_unary (UnaryFn.length id_mem_FP) (UnaryFn.const 1)
  have hdelimit : delimit ∈ FP :=
    mem_FP_of_eq (mem_FP_pair id_mem_FP (constFn_mem_FP [])) fun input => by
      simp only [pair, List.append_nil, id_eq]
  refine ⟨circuit, flatMap_range_mem_FP' hwidth ?_, fun _ _ => rfl, ?_⟩
  · have hparameter := mem_FP_pair pairFst_mem_FP
      ((UnaryFn.length pairSnd_mem_FP).replicate_mem_FP true)
    have hfixed := mem_FP_comp hparameter hdelimit
    have hinputs := (hwidth.comp pairFst_mem_FP).sub (UnaryFn.const 1)
    have hsteps := cookLevinSteps_unary budget hfixed hinputs
    have hcnf := verifierCircuit_cnf_mem_FP machine.toNTM hfixed hinputs hsteps
    exact mem_FP_comp hcnf hdelimit
  · intro rank description hlength
    apply List.ext_getElem
    · rw [List.length_map, List.length_range, seedMap_length]
    · intro i hi hj
      simp only [List.getElem_map, List.getElem_range]
      have hbit := verifierCircuitFor_eval_iff machine budget hmachine
        (pair rank (List.replicate i true)) _ description hlength
      have heq : (circuit rank i).eval description = true ↔
          (seedMap rank.length description)[i] = true := by
        simpa only [circuit, seedOutputLanguage, Set.mem_ofPred_eq, pairFst_pair,
          pairSnd_pair, List.length_replicate, List.getElem?_eq_getElem hj, Option.getD_some]
          using hbit
      exact Bool.eq_iff_iff.mpr heq

end Sandwich
