import SchubertSandwich.Permanents.CountingCookLevinReads
import SchubertSandwich.Permanents.CountingCookLevinFlatReads
import SchubertSandwich.Permanents.CountingCookLevinChoicePadding

/-!
# Unique finite assignments for a fixed tableau input

The padding units fix every choice and unused slot. The trace fixes all remaining one-hot atoms,
so any fixed input has at most one satisfying assignment over the exact declared finite domain.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- Canonical padding makes the finite tableau extension of a fixed input unique. -/
theorem flatTableau_unique (N : NTM 1) (steps positions : ℕ) (input : List Bool)
    (hexact : steps + input.length + 1 = positions)
    (first second : Fin (cookLevinVariableCount (Fintype.card N.Q) steps positions) → Bool)
    (hfirst : CNF.eval (List.ofFn first) (tableauCNFFlat N steps input) = true)
    (hsecond : CNF.eval (List.ofFn second) (tableauCNFFlat N steps input) = true)
    (hpadFirst : CNF.eval (List.ofFn first) (cookLevinPaddingCNF (Fintype.card N.Q)
      steps positions) = true)
    (hpadSecond : CNF.eval (List.ofFn second) (cookLevinPaddingCNF (Fintype.card N.Q)
      steps positions) = true) : first = second := by
  subst positions
  let positions := steps + input.length + 1
  let firstLift := pushAssignment (encOf N steps positions) (List.ofFn first)
  let secondLift := pushAssignment (encOf N steps positions) (List.ofFn second)
  have hsatFirst : CNF.eval firstLift (tableauCNF N steps input) = true :=
    (tableauCNF_eval_push N steps input (List.ofFn first)).trans hfirst
  have hsatSecond : CNF.eval secondLift (tableauCNF N steps input) = true :=
    (tableauCNF_eval_push N steps input (List.ofFn second)).trans hsecond
  have hchoices : ∀ time < steps, firstLift.get (vChoice time) =
      secondLift.get (vChoice time) := by
    intro time htime
    exact (cookLevinPadding_push_choice_false N steps positions (List.ofFn first)
      hpadFirst htime.le).trans
      (cookLevinPadding_push_choice_false N steps positions (List.ofFn second)
        hpadSecond htime.le).symm
  have hslot : ∀ slot : CookLevinSlot (Fintype.card N.Q) steps positions,
      first (cookLevinSlotEquiv _ _ _ slot) = second (cookLevinSlotEquiv _ _ _ slot) := by
    intro slot
    rw [← finiteAssignment_get first (cookLevinSlotEquiv _ _ _ slot),
      ← finiteAssignment_get second (cookLevinSlotEquiv _ _ _ slot)]
    by_cases hactive : cookLevinActiveSlot (Fintype.card N.Q) steps positions slot
    · rcases hactive with ⟨htag, hstate, hpos, hsym⟩ | ⟨htag, htape, hpos⟩ |
        ⟨htag, htape, hpos, hsym⟩
      · have h := tableau_state_agree N firstLift secondLift steps input hsatFirst hsatSecond
          hchoices (Nat.le_of_lt_succ slot.1.1.1.2.isLt) hstate
        have hflat := (liftFlat_state_get N steps positions (List.ofFn first)
          (Nat.le_of_lt_succ slot.1.1.1.2.isLt) hstate).symm.trans
          (h.trans (liftFlat_state_get N steps positions (List.ofFn second)
            (Nat.le_of_lt_succ slot.1.1.1.2.isLt) hstate))
        simpa only [cookLevinSlotEquiv_flat, htag, hpos, hsym, vStateF] using hflat
      · have h := tableau_cell_agree N firstLift secondLift steps input hsatFirst hsatSecond
          hchoices (Nat.le_of_lt_succ slot.1.1.1.2.isLt) htape hpos slot.2.isLt
        have hflat := (liftFlat_cell_get N steps positions (List.ofFn first)
          (Nat.le_of_lt_succ slot.1.1.1.2.isLt) htape (by omega) slot.2.isLt).symm.trans
          (h.trans (liftFlat_cell_get N steps positions (List.ofFn second)
            (Nat.le_of_lt_succ slot.1.1.1.2.isLt) htape (by omega) slot.2.isLt))
        simpa only [cookLevinSlotEquiv_flat, htag, vCellF] using hflat
      · have h := tableau_head_agree N firstLift secondLift steps input hsatFirst hsatSecond
          hchoices (Nat.le_of_lt_succ slot.1.1.1.2.isLt) htape hpos
        have hflat := (liftFlat_head_get N steps positions (List.ofFn first)
          (Nat.le_of_lt_succ slot.1.1.1.2.isLt) htape (by omega)).symm.trans
          (h.trans (liftFlat_head_get N steps positions (List.ofFn second)
            (Nat.le_of_lt_succ slot.1.1.1.2.isLt) htape (by omega)))
        simpa only [cookLevinSlotEquiv_flat, htag, hsym, vHeadF] using hflat
    · exact ((cookLevinPadding_eval _ _ _ _).mp hpadFirst slot hactive).trans
        ((cookLevinPadding_eval _ _ _ _).mp hpadSecond slot hactive).symm
  funext index
  simpa only [Equiv.apply_symm_apply] using
    hslot ((cookLevinSlotEquiv (Fintype.card N.Q) steps (steps + input.length + 1)).symm index)

end Permanents
