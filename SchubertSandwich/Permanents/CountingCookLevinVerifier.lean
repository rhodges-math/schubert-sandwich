import SchubertSandwich.Permanents.CountingCookLevinDecode
import SchubertSandwich.Permanents.CountingCookLevinFixedWitness
import SchubertSandwich.Permanents.CountingCookLevinParameters
import SchubertSandwich.Permanents.CountingCookLevinMachine
import SchubertSandwich.Permanents.CountingCookLevinWitnessRead

/-!
# Satisfying tableaux and accepted verifier witnesses

The decoded suffix of a satisfying tableau is accepted by the original deterministic verifier.
Conversely, every accepted fixed-width suffix has its explicit canonical finite trace assignment.
-/

namespace Permanents

open Complexity
open Complexity.SAT

/-- Every satisfying free tableau decodes to a witness accepted by the original machine verifier. -/
theorem freeWitness_mem_verifier (machine : TM 1) (budget : Polynomial ℕ)
    {verifier : Language} (hverifier : machine.DecidesInTime verifier budget.eval)
    (fixedPrefix : List Bool) (width : ℕ) (assignment : Assignment)
    (hsat : CNF.eval assignment (freeTableauCNF machine.toNTM
      (cookLevinSteps budget fixedPrefix width) fixedPrefix width) = true) :
    fixedPrefix ++ List.ofFn (tableauWitness machine.toNTM
      (cookLevinSteps budget fixedPrefix width) fixedPrefix width assignment) ∈ verifier := by
  have hfixed := (freeTableau_to_selected machine.toNTM (cookLevinSteps budget fixedPrefix width)
    fixedPrefix width assignment hsat).1
  have haccept := (tableauCNFFlat_satisfiable_iff machine.toNTM
    (cookLevinSteps budget fixedPrefix width) _).mp ⟨assignment, hfixed⟩
  apply (machine.toNTM_decidesInTime hverifier).2 _ |>.mpr
  have hsteps : budget.eval (fixedPrefix ++ List.ofFn (tableauWitness machine.toNTM
      (cookLevinSteps budget fixedPrefix width) fixedPrefix width assignment)).length =
        cookLevinSteps budget fixedPrefix width := by
    simp only [cookLevinSteps, List.length_append, List.length_ofFn, List.length_replicate]
  dsimp only
  rw [hsteps]
  exact haccept

/-- An accepted witness has a canonical satisfying finite assignment of the free formula. -/
theorem verifierWitness_satisfies_free (machine : TM 1) (budget : Polynomial ℕ)
    {verifier : Language} (hverifier : machine.DecidesInTime verifier budget.eval)
    (fixedPrefix : List Bool) (width : ℕ) (given : Fin width → Bool)
    (hgiven : fixedPrefix ++ List.ofFn given ∈ verifier) :
    CNF.eval (List.ofFn (flatTraceBits machine.toNTM (fixedPrefix ++ List.ofFn given)
      (cookLevinSteps budget fixedPrefix width) (cookLevinPositions budget fixedPrefix width)))
      (freeTableauCNF machine.toNTM (cookLevinSteps budget fixedPrefix width)
        fixedPrefix width) = true := by
  have haccept := (verifier_trace_accepts_iff machine budget hverifier
    (fixedPrefix ++ List.ofFn given)).mpr hgiven
  have hsteps : budget.eval (fixedPrefix ++ List.ofFn given).length =
      cookLevinSteps budget fixedPrefix width := by
    simp only [cookLevinSteps, List.length_append, List.length_ofFn, List.length_replicate]
  rw [hsteps] at haccept
  exact canonicalWitness_satisfies_free machine.toNTM (cookLevinSteps budget fixedPrefix width)
    fixedPrefix width given haccept.1 haccept.2

/-- An accepted witness's finite trace also satisfies the original fixed-input tableau. -/
theorem verifierWitness_satisfies_tableau (machine : TM 1) (budget : Polynomial ℕ)
    {verifier : Language} (hverifier : machine.DecidesInTime verifier budget.eval)
    (fixedPrefix : List Bool) (width : ℕ) (given : Fin width → Bool)
    (hgiven : fixedPrefix ++ List.ofFn given ∈ verifier) :
    CNF.eval (List.ofFn (flatTraceBits machine.toNTM (fixedPrefix ++ List.ofFn given)
      (cookLevinSteps budget fixedPrefix width) (cookLevinPositions budget fixedPrefix width)))
      (tableauCNFFlat machine.toNTM (cookLevinSteps budget fixedPrefix width)
        (fixedPrefix ++ List.ofFn given)) = true := by
  have haccept := (verifier_trace_accepts_iff machine budget hverifier
    (fixedPrefix ++ List.ofFn given)).mpr hgiven
  have hsteps : budget.eval (fixedPrefix ++ List.ofFn given).length =
      cookLevinSteps budget fixedPrefix width := by
    simp only [cookLevinSteps, List.length_append, List.length_ofFn, List.length_replicate]
  rw [hsteps] at haccept
  exact flatTraceBits_tableau_eval machine.toNTM _ _ _
    (by simp only [cookLevinPositions, List.length_append, List.length_ofFn,
      List.length_replicate]) haccept.1 haccept.2

/-- Decoding the canonical accepting tableau recovers the accepted fixed-width witness exactly. -/
theorem verifierWitness_recovers (machine : TM 1) (budget : Polynomial ℕ)
    {verifier : Language} (hverifier : machine.DecidesInTime verifier budget.eval)
    (fixedPrefix : List Bool) (width : ℕ) (given : Fin width → Bool)
    (hgiven : fixedPrefix ++ List.ofFn given ∈ verifier) :
    tableauWitness machine.toNTM (cookLevinSteps budget fixedPrefix width) fixedPrefix width
      (List.ofFn (flatTraceBits machine.toNTM (fixedPrefix ++ List.ofFn given)
        (cookLevinSteps budget fixedPrefix width)
        (cookLevinPositions budget fixedPrefix width))) = given :=
  tableauWitness_of_tableau machine.toNTM _ fixedPrefix width given _
    (verifierWitness_satisfies_tableau machine budget hverifier fixedPrefix width given hgiven)

end Permanents
