import SchubertSandwich.Permanents.CountingCookLevinSlots
import Complexitylib.SAT.CookLevin

/-!
# Exact finite bounds for emitted tableau atoms

The finite slot encoding agrees with the existing mixed-radix emitter. States, choices, cells and
heads therefore lie in one fixed polynomial-size variable box, without changing their indices.
-/

namespace Permanents

open Complexity.SAT

/-- The finite slot index is exactly the flat variable used by the Cook-Levin emitter. -/
theorem cookLevinSlotEquiv_flat (states steps positions : ℕ)
    (slot : CookLevinSlot states steps positions) :
    (cookLevinSlotEquiv states steps positions slot).val =
      Tableau.flatVar (steps + 1) (max states 3) (positions + 2) 4
        slot.1.1.1.1.val slot.1.1.1.2.val slot.1.1.2.val slot.1.2.val slot.2.val :=
  cookLevinSlotEquiv_val states steps positions slot

/-- The finite slot's injective renaming is its original tagged tableau atom. -/
theorem cookLevinSlot_encOf (N : Complexity.NTM 1) (steps positions : ℕ)
    (slot : CookLevinSlot (Fintype.card N.Q) steps positions) :
    Tableau.encOf N steps positions (cookLevinSlotEquiv _ _ _ slot).val =
      if slot.1.1.1.1.val = 2 then
        Tableau.enc 2 slot.1.1.1.2.val slot.1.1.2.val (Nat.pair slot.1.2.val slot.2.val) 0
      else Tableau.enc slot.1.1.1.1.val slot.1.1.1.2.val slot.1.1.2.val
        slot.1.2.val slot.2.val := by
  rw [Tableau.encOf, cookLevinSlotEquiv_flat, Tableau.flatToEnc]
  obtain ⟨hsymbol, hposition, htape, htime, htag⟩ := Tableau.flatVar_decode
    slot.1.1.1.2.isLt slot.1.1.2.isLt slot.1.2.isLt slot.2.isLt
  rw [hsymbol, hposition, htape, htime, htag]

/-- Distinct symbol digits at one fixed cell have distinct flat variable indices. -/
theorem flatCell_symbol_injective (states steps positions time tape position : ℕ) :
    Function.Injective (Tableau.vCellF states steps positions time tape position) := by
  intro first second h
  exact Nat.add_left_cancel h

end Permanents
