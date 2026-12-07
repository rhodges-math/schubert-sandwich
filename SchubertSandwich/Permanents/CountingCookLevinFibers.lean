import SchubertSandwich.Permanents.CountingCookLevinDecode
import SchubertSandwich.Permanents.CountingCookLevinFlatUnique

/-!
# Uniqueness in each decoded witness fibre

Two satisfying free tableaux with the same decoded witness satisfy the same fixed-input tableau.
Canonical finite-assignment uniqueness then identifies their complete bit vectors.
-/

namespace Permanents

open Complexity
open Complexity.SAT

/-- A satisfying free tableau is uniquely determined by its decoded fixed-width witness. -/
theorem freeAssignments_unique_of_witness_eq (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool)
    (width : ℕ)
    (first second : Fin (cookLevinVariableCount (Fintype.card N.Q) steps
      (steps + (fixedPrefix ++ List.replicate width false).length + 1)) → Bool)
    (hfirst : CNF.eval (List.ofFn first) (freeTableauCNF N steps fixedPrefix width) = true)
    (hsecond : CNF.eval (List.ofFn second) (freeTableauCNF N steps fixedPrefix width) = true)
    (hwitness : tableauWitness N steps fixedPrefix width (List.ofFn first) =
      tableauWitness N steps fixedPrefix width (List.ofFn second)) : first = second := by
  obtain ⟨hfixedFirst, hpadFirst⟩ := freeTableau_to_selected N steps fixedPrefix width _ hfirst
  obtain ⟨hfixedSecond, hpadSecond⟩ := freeTableau_to_selected N steps fixedPrefix width _ hsecond
  rw [hwitness] at hfixedFirst
  exact flatTableau_unique N steps _
    (fixedPrefix ++ List.ofFn (tableauWitness N steps fixedPrefix width (List.ofFn second)))
    (by simp only [List.length_append, List.length_ofFn, List.length_replicate])
    first second hfixedFirst hfixedSecond hpadFirst hpadSecond

/-- The decoded-witness map is injective on the finite satisfying-assignment type. -/
theorem freeWitness_injective (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool) (width : ℕ) :
    Function.Injective (fun record : FiniteSatisfyingAssignment
      (cookLevinVariableCount (Fintype.card N.Q) steps
        (steps + (fixedPrefix ++ List.replicate width false).length + 1))
      (freeTableauCNF N steps fixedPrefix width) =>
        tableauWitness N steps fixedPrefix width (List.ofFn record.val)) := by
  intro first second hsame
  apply Subtype.ext
  exact freeAssignments_unique_of_witness_eq N steps fixedPrefix width _ _
    first.property second.property hsame

end Permanents
