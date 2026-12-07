import SchubertSandwich.Permanents.CountingCookLevinWitness

/-!
# Decoding a satisfying tableau into its fixed witness input

Only the start family changes when the witness bits are read. Every other emitted family uses
the same time and position bounds, and the explicit canonical padding units remain satisfied.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- A satisfying free tableau is the fixed tableau of its decoded witness, with the same padding. -/
theorem freeTableau_to_selected (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool)
    (width : ℕ) (assignment : Assignment)
    (hsat : CNF.eval assignment (freeTableauCNF N steps fixedPrefix width) = true) :
    CNF.eval assignment (tableauCNFFlat N steps
      (fixedPrefix ++ List.ofFn (tableauWitness N steps fixedPrefix width assignment))) = true ∧
    CNF.eval assignment (cookLevinPaddingCNF (Fintype.card N.Q) steps
      (steps + (fixedPrefix ++ List.replicate width false).length + 1)) = true := by
  obtain ⟨hstates, hcells, hheads, hstart, hframe, hactive, haccept, hpadding⟩ :=
    (freeTableauCNF_eval_split N steps fixedPrefix width assignment).mp hsat
  refine ⟨?_, hpadding⟩
  apply (tableauCNFFlat_eval_split N steps _ assignment).mpr
  have hpositions : steps + (fixedPrefix ++ List.ofFn
      (tableauWitness N steps fixedPrefix width assignment)).length + 1 =
      steps + (fixedPrefix ++ List.replicate width false).length + 1 := by
    simp only [List.length_append, List.length_ofFn, List.length_replicate]
  rw [hpositions]
  exact ⟨hstates, hcells, hheads, freeStart_selects_witness N steps fixedPrefix width assignment
    hstart, hframe, hactive, haccept⟩

end Permanents
