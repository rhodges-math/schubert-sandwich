import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# The exact finite box of tableau variables

Four tags distinguish states, choices, cells and heads. The remaining four digits use the emitted
tableau's time, state-or-tape, position and symbol radices, including every unused padding slot.
-/

namespace Permanents

/-- The full mixed-radix variable count, before unused variables are fixed by negative units. -/
def cookLevinVariableCount (states steps positions : ℕ) : ℕ :=
  4 * (steps + 1) * max states 3 * (positions + 2) * 4

/-- The five bounded coordinates of one variable in the emitted tableau box. -/
abbrev CookLevinSlot (states steps positions : ℕ) :=
  (((Fin 4 × Fin (steps + 1)) × Fin (max states 3)) × Fin (positions + 2)) × Fin 4

/-- Iterated finite-product encoding lists every flat slot exactly once. -/
def cookLevinSlotEquiv (states steps positions : ℕ) :
    CookLevinSlot states steps positions ≃ Fin (cookLevinVariableCount states steps positions) :=
  (Equiv.prodCongr
    ((Equiv.prodCongr
      ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin (max states 3)))).trans
        finProdFinEquiv)
      (Equiv.refl (Fin (positions + 2)))).trans finProdFinEquiv)
    (Equiv.refl (Fin 4))).trans finProdFinEquiv

/-- The finite-box encoding uses the same most-significant-tag mixed-radix arithmetic. -/
theorem cookLevinSlotEquiv_val (states steps positions : ℕ)
    (slot : CookLevinSlot states steps positions) :
    (cookLevinSlotEquiv states steps positions slot).val =
      (((slot.1.1.1.1.val * (steps + 1) + slot.1.1.1.2.val) * max states 3 +
        slot.1.1.2.val) * (positions + 2) + slot.1.2.val) * 4 + slot.2.val := by
  change slot.2.val + 4 * (slot.1.2.val + (positions + 2) *
    (slot.1.1.2.val + max states 3 *
      (slot.1.1.1.2.val + (steps + 1) * slot.1.1.1.1.val))) = _
  ring

/-- The slot type has precisely the stated full variable count. -/
theorem cookLevinSlot_card (states steps positions : ℕ) :
    Fintype.card (CookLevinSlot states steps positions) =
      cookLevinVariableCount states steps positions :=
  (Fintype.card_congr (cookLevinSlotEquiv states steps positions)).trans (Fintype.card_fin _)

end Permanents
