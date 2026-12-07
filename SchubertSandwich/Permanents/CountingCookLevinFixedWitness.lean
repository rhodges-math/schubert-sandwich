import SchubertSandwich.Permanents.CountingCookLevinWitnessStart
import SchubertSandwich.Permanents.CountingCookLevinTraceAssignment

/-!
# Canonical extensions of fixed accepting witnesses

A fixed witness tableau also satisfies the free start family. Its explicit finite trace vector
satisfies the same padding, giving a concrete satisfying assignment for each accepting witness.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- A fixed witness tableau and the common padding imply the complete free-witness formula. -/
theorem fixedTableau_to_free (N : NTM 1) (steps : ℕ) (fixedPrefix witness : List Bool)
    (width : ℕ) (hlength : witness.length = width) (assignment : Assignment)
    (hsat : CNF.eval assignment (tableauCNFFlat N steps (fixedPrefix ++ witness)) = true)
    (hpadding : CNF.eval assignment (cookLevinPaddingCNF (Fintype.card N.Q) steps
      (steps + (fixedPrefix ++ List.replicate width false).length + 1)) = true) :
    CNF.eval assignment (freeTableauCNF N steps fixedPrefix width) = true := by
  obtain ⟨hstates, hcells, hheads, hstart, hframe, hactive, haccept⟩ :=
    (tableauCNFFlat_eval_split N steps _ assignment).mp hsat
  have hpositions : steps + (fixedPrefix ++ witness).length + 1 =
      steps + (fixedPrefix ++ List.replicate width false).length + 1 := by
    simp only [List.length_append, hlength, List.length_replicate]
  rw [hpositions] at hstates hcells hheads hframe hactive haccept
  exact (freeTableauCNF_eval_split N steps fixedPrefix width assignment).mpr
    ⟨hstates, hcells, hheads,
      startClausesF_implies_freeStart N steps fixedPrefix witness width hlength assignment hstart,
      hframe, hactive, haccept, hpadding⟩

/-- The canonical finite trace extends each accepting witness to the free formula. -/
theorem canonicalWitness_satisfies_free (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool)
    (width : ℕ) (given : Fin width → Bool)
    (hhalt : (fcfg N (fixedPrefix ++ List.ofFn given) (fun _ => false) steps).state = N.qhalt)
    (houtput : (fcfg N (fixedPrefix ++ List.ofFn given) (fun _ => false) steps).output.cells 1 =
      Γ.one) :
    CNF.eval (List.ofFn (flatTraceBits N (fixedPrefix ++ List.ofFn given) steps
      (steps + (fixedPrefix ++ List.replicate width false).length + 1)))
        (freeTableauCNF N steps fixedPrefix width) = true := by
  apply fixedTableau_to_free N steps fixedPrefix (List.ofFn given) width List.length_ofFn
  · exact flatTraceBits_tableau_eval N _ steps _
      (by simp only [List.length_append, List.length_ofFn, List.length_replicate]) hhalt houtput
  · exact flatTraceBits_padding N _ steps _ (by omega)

end Permanents
