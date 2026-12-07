import SchubertSandwich.RelativizedClasses.Oracles
import SchubertSandwich.RelativizedClasses.DecisionBridge

/-!
# Elementary oracle-class inclusions

Ordinary polynomial-time functions can ignore the oracle, and the oracle language itself needs
only one query. Boolean flag verifiers therefore embed directly in the relative language class.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- A polynomial-time function remains polynomial-time with access to any oracle. -/
theorem FP_subset_FPRel (oracle : Language) : FP ⊆ FPRel oracle := by
  intro f hf
  refine ⟨0, (fun _ => []), (fun z => f (pairFst z)), constFn_mem_FP [],
    mem_FP_comp pairFst_mem_FP hf, ?_⟩
  intro x
  simp only [Polynomial.eval_zero, transcript_zero, pairFst_pair]

/-- A relative polynomial-time machine decides its own oracle with a single query. -/
theorem oracle_mem_PRel (oracle : Language) : oracle ∈ PRel oracle := by
  refine ⟨(fun x => decide (x ∈ oracle)), ?_, ?_⟩
  · refine ⟨1, pairFst, pairSnd, pairFst_mem_FP, pairSnd_mem_FP, ?_⟩
    intro x
    simp only [Polynomial.eval_one, transcript, pairFst_pair, pairSnd_pair, List.nil_append]
  · intro x
    simp

/-- A polynomial-time Boolean verifier belongs to every relative polynomial-time class. -/
theorem mem_PRel_of_fpPred (oracle : Language) {language : Language}
    (h : FPPred language) : language ∈ PRel oracle := by
  obtain ⟨verdict, hflag, hcorrect⟩ := h
  exact ⟨verdict, FP_subset_FPRel oracle hflag, hcorrect⟩

/-- Ordinary polynomial-time decision remains polynomial-time with access to any oracle. -/
theorem P_subset_PRel (oracle : Language) : P ⊆ PRel oracle :=
  fun _ h => mem_PRel_of_fpPred oracle (fpPred_of_mem_P h)

/-- Ordinary polynomial witness counts remain in the relative counting class for any oracle. -/
theorem SharpP_subset_SharpPRel (oracle : Language) : SharpP ⊆ SharpPRel oracle := by
  rintro f ⟨p, verifier, htime, hcount⟩
  exact ⟨p, verifier, P_subset_PRel oracle htime, hcount⟩

end RelativizedClasses
