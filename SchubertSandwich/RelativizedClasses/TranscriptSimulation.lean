import SchubertSandwich.RelativizedClasses.Basic
import SchubertSandwich.RelativizedClasses.Lengths

/-!
# Simulating polynomial-time oracle answers

If the oracle has a polynomial-time Boolean decider, each transcript step is polynomial-time.
The stored state grows by one bit per query, so polynomial iteration simulates the complete program.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- Preserve the original input and append one oracle answer to the stored transcript. -/
def transcriptStep (oracle : Language) (query : List Bool → List Bool)
    (state : List Bool) : List Bool :=
  pair (pairFst state) (pairSnd state ++ [decide (query state ∈ oracle)])

/-- On a paired state, one transcript step makes precisely the next adaptive query. -/
theorem transcriptStep_pair (oracle : Language) (query : List Bool → List Bool)
    (x answers : List Bool) :
    transcriptStep oracle query (pair x answers) =
      pair x (answers ++ [decide (query (pair x answers) ∈ oracle)]) := by
  simp only [transcriptStep, pairFst_pair, pairSnd_pair]

/-- Iterating the packed transition stores exactly the chronological answer transcript. -/
theorem transcriptStep_iterate (oracle : Language) (query : List Bool → List Bool)
    (x : List Bool) (rounds : ℕ) :
    (transcriptStep oracle query)^[rounds] (pair x []) =
      pair x (transcript oracle query x rounds) := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      rw [Function.iterate_succ_apply', ih, transcriptStep_pair, transcript_succ]

/-- A transcript transition is polynomial-time when its query and the oracle verdict are. -/
theorem transcriptStep_mem_FP {oracle : Language} (horacle : FPPred oracle)
    {query : List Bool → List Bool} (hquery : query ∈ FP) :
    transcriptStep oracle query ∈ FP := by
  classical
  let : DecidablePred (fun x => x ∈ oracle) := fun _ => Classical.propDecidable _
  have hflag : (fun x => [decide (x ∈ oracle)]) ∈ FP :=
    FPPred.flag_mem_FP (p := fun x => x ∈ oracle) horacle
  exact mem_FP_pair pairFst_mem_FP
    (Cobham.appendFn_mem_FP pairSnd_mem_FP (mem_FP_comp hquery hflag))

/-- Polynomially many adaptive queries to a polynomial-time oracle have an FP transcript. -/
theorem transcript_mem_FP {oracle : Language} (horacle : FPPred oracle)
    {query : List Bool → List Bool} (hquery : query ∈ FP) (budget : Polynomial ℕ) :
    (fun x => transcript oracle query x (budget.eval x.length)) ∈ FP := by
  have hstep := transcriptStep_mem_FP horacle hquery
  have hinit := mem_FP_pair id_mem_FP (constFn_mem_FP [])
  have hruler := (polynomialLength_unary budget).mem_FP
  have hloop := iterate_mem_FP_of_step_le hstep hinit hruler 1 (by
    intro x rounds _
    simp only [transcriptStep_iterate, pair_length, transcript_length]
    omega)
  exact mem_FP_of_eq (mem_FP_comp hloop pairSnd_mem_FP) (fun x => by
    simp only [Function.comp_apply, id_eq, List.length_replicate,
      transcriptStep_iterate, pairSnd_pair])

/-- Relative function programs can be simulated in FP when the oracle has an FP verdict. -/
theorem FPRel_subset_FP_of_fpPred {oracle : Language} (horacle : FPPred oracle) :
    FPRel oracle ⊆ FP := by
  rintro f ⟨budget, query, output, hquery, houtput, hcorrect⟩
  have hanswers := transcript_mem_FP horacle hquery budget
  exact mem_FP_of_eq (mem_FP_comp (mem_FP_pair id_mem_FP hanswers) houtput)
    (fun x => (hcorrect x).symm)

/-- A polynomial-time oracle adds no polynomial-time functions. -/
theorem FPRel_eq_FP {oracle : Language} (horacle : oracle ∈ P) : FPRel oracle = FP :=
  Set.Subset.antisymm (FPRel_subset_FP_of_fpPred (fpPred_of_mem_P horacle))
    (FP_subset_FPRel oracle)

/-- A polynomial-time oracle adds no polynomial-time decision languages. -/
theorem PRel_eq_P {oracle : Language} (horacle : oracle ∈ P) : PRel oracle = P := by
  apply Set.Subset.antisymm
  · rintro language ⟨verdict, hflag, hcorrect⟩
    exact mem_P_of_fpPred ⟨verdict, FPRel_subset_FP_of_fpPred
      (fpPred_of_mem_P horacle) hflag, hcorrect⟩
  · exact P_subset_PRel oracle

/-- A polynomial-time oracle adds no polynomial witness-counting functions. -/
theorem SharpPRel_eq_SharpP {oracle : Language} (horacle : oracle ∈ P) :
    SharpPRel oracle = SharpP := by
  apply Set.Subset.antisymm
  · rintro f ⟨p, verifier, htime, hcount⟩
    exact ⟨p, verifier, by simpa only [PRel_eq_P horacle] using htime, hcount⟩
  · exact SharpP_subset_SharpPRel oracle

end RelativizedClasses
