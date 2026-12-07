import SchubertSandwich.Permanents.CountingCookLevinWitness
import SchubertSandwich.Permanents.CountingCookLevinFlat

/-!
# Exact recovery of a fixed witness suffix

An initial zero symbol and the exactly-one constraint exclude the one-symbol bit; an initial one
sets it true. Reading these bits therefore recovers the fixed suffix with no alternative encoding.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- Reading the free-cell one bits recovers any fixed-width suffix under the one-hot constraints. -/
theorem tableauWitness_of_start (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool) (width : ℕ)
    (given : Fin width → Bool) (assignment : Assignment)
    (hstart : CNF.eval assignment (startClausesF N steps (fixedPrefix ++ List.ofFn given)) = true)
    (hone : CNF.eval assignment (oneHotCellsF (Fintype.card N.Q) steps
      (steps + (fixedPrefix ++ List.replicate width false).length + 1)) = true) :
    tableauWitness N steps fixedPrefix width assignment = given := by
  let positions := steps + (fixedPrefix ++ List.replicate width false).length + 1
  have hpositions : steps + (fixedPrefix ++ List.ofFn given).length + 1 = positions := by
    simp only [List.length_append, List.length_ofFn, List.length_replicate, positions]
  obtain ⟨_, _, hcells⟩ := (startClausesF_eval N steps _ assignment).mp hstart
  rw [hpositions] at hcells
  funext index
  let position := fixedPrefix.length + index.val + 1
  have hposition : position ≤ positions := by
    dsimp [position, positions]
    simp only [List.length_append, List.length_replicate]
    omega
  have hread := hcells 0 (by decide) position hposition
  have hsymbol : initCellSym (fixedPrefix ++ List.ofFn given) 0 position =
      Γ.ofBool (given index) := by
    simpa only [List.getElem_ofFn] using initCellSym_witness fixedPrefix (List.ofFn given)
      ⟨index.val, by simpa only [List.length_ofFn] using index.isLt⟩
  rw [hsymbol] at hread
  change assignment.get (vCellF (Fintype.card N.Q) steps positions
    0 0 position (symIdx Γ.one)) = given index
  cases hbit : given index with
  | true => simpa only [hbit, Γ.ofBool] using hread
  | false =>
    have hzero : assignment.get (vCellF (Fintype.card N.Q) steps positions
        0 0 position (symIdx Γ.zero)) = true := by
      simpa only [hbit, Γ.ofBool] using hread
    apply Bool.eq_false_iff.mpr
    intro hvalue
    have hcell := (oneHotCellsF_eval (Fintype.card N.Q) steps positions assignment).mp hone
      0 (by omega) 0 (by decide) position hposition
    have heq := oneHot_unique hcell
      (List.mem_map.mpr ⟨0, List.mem_range.mpr (by decide), rfl⟩)
      (List.mem_map.mpr ⟨1, List.mem_range.mpr (by decide), rfl⟩) hzero hvalue
    have hindices := flatCell_symbol_injective (Fintype.card N.Q) steps positions 0 0 position heq
    exact Nat.zero_ne_one hindices

/-- Every satisfied fixed-input tableau recovers its original declared witness suffix. -/
theorem tableauWitness_of_tableau (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool) (width : ℕ)
    (given : Fin width → Bool) (assignment : Assignment)
    (hsat : CNF.eval assignment (tableauCNFFlat N steps (fixedPrefix ++ List.ofFn given)) = true) :
    tableauWitness N steps fixedPrefix width assignment = given := by
  obtain ⟨_, hcells, _, hstart, _⟩ :=
    (tableauCNFFlat_eval_split N steps _ assignment).mp hsat
  have hpositions : steps + (fixedPrefix ++ List.ofFn given).length + 1 =
      steps + (fixedPrefix ++ List.replicate width false).length + 1 := by
    simp only [List.length_append, List.length_ofFn, List.length_replicate]
  rw [hpositions] at hcells
  exact tableauWitness_of_start N steps fixedPrefix width given assignment hstart hcells

end Permanents
