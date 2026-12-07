import SchubertSandwich.Permanents.CountingCookLevinInputCells

/-!
# Reading the fixed-width witness from free start cells

The one-symbol variable at each declared input position records its witness bit. Every satisfied
free start family is therefore the original start configuration of one exact fixed-width suffix.
-/

noncomputable section

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- Read the Boolean witness from its exact initial one-symbol cell variables. -/
def tableauWitness (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool) (width : ℕ)
    (assignment : Assignment) : Fin width → Bool :=
  fun index => assignment.get (vCellF (Fintype.card N.Q) steps
    (steps + (fixedPrefix ++ List.replicate width false).length + 1)
    0 0 (fixedPrefix.length + index.val + 1) (symIdx Γ.one))

/-- A satisfied free start family fixes the initial configuration of its decoded witness. -/
theorem freeStart_selects_witness (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool)
    (width : ℕ) (assignment : Assignment)
    (hstart : CNF.eval assignment (freeStartClausesF N steps fixedPrefix width) = true) :
    CNF.eval assignment (startClausesF N steps
      (fixedPrefix ++ List.ofFn (tableauWitness N steps fixedPrefix width assignment))) = true := by
  let positions := steps + (fixedPrefix ++ List.replicate width false).length + 1
  let selected := List.ofFn (tableauWitness N steps fixedPrefix width assignment)
  have hlength : selected.length = width := List.length_ofFn
  have hpositions : steps + (fixedPrefix ++ selected).length + 1 = positions := by
    simp only [List.length_append, hlength, List.length_replicate, positions]
  obtain ⟨hstate, hheads, hcells⟩ :=
    (freeStartClausesF_eval N steps fixedPrefix width assignment).mp
    hstart
  apply (startClausesF_eval N steps (fixedPrefix ++ selected) assignment).mpr
  rw [hpositions]
  refine ⟨hstate, hheads, ?_⟩
  intro tape htape position hposition
  have hcell := (freeInputClauseF_eval assignment (Fintype.card N.Q) steps positions
    fixedPrefix width tape position).mp (hcells tape htape position hposition)
  by_cases hmask : witnessInputPosition fixedPrefix.length width tape position
  · rw [ite_eq_left hmask] at hcell
    obtain ⟨rfl, hlow, hhigh⟩ := hmask
    let index : Fin width := ⟨position - fixedPrefix.length - 1, by omega⟩
    have hpos : fixedPrefix.length + index.val + 1 = position := by dsimp [index]; omega
    let selectedIndex : Fin selected.length := ⟨index.val, by rw [hlength]; exact index.isLt⟩
    have hsymbol : initCellSym (fixedPrefix ++ selected) 0 position =
        Γ.ofBool selected[index.val] := by
      simpa only [selectedIndex, hpos] using initCellSym_witness fixedPrefix selected selectedIndex
    have hbit : selected[index.val] = assignment.get (vCellF (Fintype.card N.Q) steps positions
        0 0 position (symIdx Γ.one)) := by
      dsimp only [selected]
      rw [List.getElem_ofFn]
      change assignment.get (vCellF (Fintype.card N.Q) steps positions
        0 0 (fixedPrefix.length + index.val + 1) (symIdx Γ.one)) = _
      rw [hpos]
    rw [hsymbol, hbit]
    cases hvalue : assignment.get
        (vCellF (Fintype.card N.Q) steps positions 0 0 position (symIdx Γ.one)) with
    | false =>
      have hzero := hcell.resolve_right (by simp [hvalue])
      simpa only [hvalue, Γ.ofBool] using hzero
    | true => simp only [hvalue, Γ.ofBool]
  · rw [ite_eq_right hmask] at hcell
    have hsymbol : initCellSym (fixedPrefix ++ selected) tape position =
        initCellSym (fixedPrefix ++ List.replicate width false) tape position := by
      by_cases htapeZero : tape = 0
      · subst tape
        by_cases hprefix : position ≤ fixedPrefix.length
        · exact initCellSym_prefix fixedPrefix selected _ hprefix
        · have hafter : fixedPrefix.length + selected.length < position := by
            simp only [witnessInputPosition, true_and] at hmask
            omega
          exact initCellSym_after fixedPrefix selected _
            (hlength.trans (List.length_replicate ..).symm) hafter
      · exact initCellSym_noninput _ _ htapeZero
    rw [hsymbol]
    exact hcell

end Permanents
