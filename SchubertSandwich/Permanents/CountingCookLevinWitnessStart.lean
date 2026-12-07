import SchubertSandwich.Permanents.CountingCookLevinWitness

/-!
# Fixed witness starts satisfy the free start clauses

A fixed Boolean suffix supplies one of the two allowed symbols at each free cell. All cells
outside its segment have the same symbol as the zero template, so no other start condition changes.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- Every fixed-width witness start configuration satisfies the free witness start family. -/
theorem startClausesF_implies_freeStart (N : NTM 1) (steps : ℕ) (fixedPrefix witness : List Bool)
    (width : ℕ) (hlength : witness.length = width) (assignment : Assignment)
    (hstart : CNF.eval assignment (startClausesF N steps (fixedPrefix ++ witness)) = true) :
    CNF.eval assignment (freeStartClausesF N steps fixedPrefix width) = true := by
  let positions := steps + (fixedPrefix ++ List.replicate width false).length + 1
  have hpositions : steps + (fixedPrefix ++ witness).length + 1 = positions := by
    simp only [List.length_append, hlength, List.length_replicate, positions]
  obtain ⟨hstate, hheads, hcells⟩ := (startClausesF_eval N steps _ assignment).mp hstart
  rw [hpositions] at hstate hheads hcells
  apply (freeStartClausesF_eval N steps fixedPrefix width assignment).mpr
  refine ⟨hstate, hheads, ?_⟩
  intro tape htape position hposition
  have hread := hcells tape htape position hposition
  apply (freeInputClauseF_eval assignment (Fintype.card N.Q) steps positions
    fixedPrefix width tape position).mpr
  by_cases hmask : witnessInputPosition fixedPrefix.length width tape position
  · rw [ite_eq_left hmask]
    obtain ⟨rfl, hlow, hhigh⟩ := hmask
    let index : Fin witness.length := ⟨position - fixedPrefix.length - 1, by omega⟩
    have hpos : fixedPrefix.length + index.val + 1 = position := by dsimp [index]; omega
    have hsymbol : initCellSym (fixedPrefix ++ witness) 0 position =
        Γ.ofBool witness[index.val] := by
      simpa only [hpos] using initCellSym_witness fixedPrefix witness index
    rw [hsymbol] at hread
    cases hbit : witness[index.val] with
    | false => exact Or.inl (by simpa only [hbit, Γ.ofBool] using hread)
    | true => exact Or.inr (by simpa only [hbit, Γ.ofBool] using hread)
  · rw [ite_eq_right hmask]
    have hmask' : ¬witnessInputPosition fixedPrefix.length witness.length tape position := by
      simpa only [hlength] using hmask
    have hsymbol := initCellSym_outside_witness fixedPrefix witness
      (List.replicate width false) (hlength.trans (List.length_replicate ..).symm) hmask'
    rw [← hsymbol]
    exact hread

end Permanents
