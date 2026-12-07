import SchubertSandwich.Permanents.CountingCookLevinFlat
import SchubertSandwich.Permanents.CountingCookLevinPadding

/-!
# The support of the canonical deterministic trace

Every true variable listed by the existing trace assignment has an active finite slot. The state,
cell and head bounds give its explicit preimage in the same mixed-radix box used by the emitter.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- Every true atom of the all-false-choice trace has one active slot in the finite box. -/
theorem traceVars_has_activeSlot (N : NTM 1) (input : List Bool) (steps positions : ℕ)
    (hpositions : steps ≤ positions) {variableIndex : ℕ}
    (hmem : variableIndex ∈ ftraceVars N input (fun _ => false) steps positions) :
    ∃ slot : CookLevinSlot (Fintype.card N.Q) steps positions,
      encOf N steps positions (cookLevinSlotEquiv _ _ _ slot).val = variableIndex ∧
        cookLevinActiveSlot (Fintype.card N.Q) steps positions slot := by
  have hchoices : (List.range steps).filterMap
      (fun time => if false then some (vChoice time) else none) = [] := by simp
  simp only [ftraceVars, hchoices, List.append_nil, List.mem_append, or_assoc] at hmem
  rcases hmem with hstate | hcell | hhead
  · obtain ⟨time, htime, rfl⟩ := List.mem_map.mp hstate
    let slot : CookLevinSlot (Fintype.card N.Q) steps positions :=
      ((((⟨0, by decide⟩, ⟨time, List.mem_range.mp htime⟩),
        ⟨stateIdx N (fcfg N input (fun _ => false) time).state,
          lt_of_lt_of_le (stateIdx_lt N _) (le_max_left _ _)⟩),
        ⟨0, by omega⟩), ⟨0, by decide⟩)
    refine ⟨slot, ?_, ?_⟩
    · simp only [cookLevinSlot_encOf, slot, OfNat.zero_ne_ofNat, ↓reduceIte, vState]
    · exact Or.inl ⟨rfl, stateIdx_lt N _, rfl, rfl⟩
  · obtain ⟨time, htime, hmem⟩ := List.mem_flatMap.mp hcell
    obtain ⟨tape, htape, hmem⟩ := List.mem_flatMap.mp hmem
    obtain ⟨position, hposition, rfl⟩ := List.mem_map.mp hmem
    have htape' : tape < 3 := List.mem_range.mp htape
    have hposition' : position ≤ positions := Nat.le_of_lt_succ (List.mem_range.mp hposition)
    let slot : CookLevinSlot (Fintype.card N.Q) steps positions :=
      ((((⟨2, by decide⟩, ⟨time, List.mem_range.mp htime⟩),
        ⟨tape, htape'.trans_le (le_max_right _ _)⟩), ⟨position, by omega⟩),
        ⟨symIdx (fcellSym N input (fun _ => false) time tape position), symIdx_lt _⟩)
    refine ⟨slot, ?_, ?_⟩
    · simp only [cookLevinSlot_encOf, slot, ↓reduceIte, vCell]
    · exact Or.inr (Or.inl ⟨rfl, htape', hposition'⟩)
  · obtain ⟨time, htime, hmem⟩ := List.mem_flatMap.mp hhead
    obtain ⟨tape, htape, rfl⟩ := List.mem_map.mp hmem
    have htape' : tape < 3 := List.mem_range.mp htape
    have htime' : time ≤ steps := Nat.le_of_lt_succ (List.mem_range.mp htime)
    have hheadBound := (fheadPos_le N input (fun _ => false) time tape).trans
      (htime'.trans hpositions)
    let slot : CookLevinSlot (Fintype.card N.Q) steps positions :=
      ((((⟨3, by decide⟩, ⟨time, List.mem_range.mp htime⟩),
        ⟨tape, htape'.trans_le (le_max_right _ _)⟩),
        ⟨fheadPos N input (fun _ => false) time tape, by omega⟩), ⟨0, by decide⟩)
    refine ⟨slot, ?_, ?_⟩
    · norm_num [cookLevinSlot_encOf, slot, vHead]
    · exact Or.inr (Or.inr ⟨rfl, htape', hheadBound, rfl⟩)

end Permanents
