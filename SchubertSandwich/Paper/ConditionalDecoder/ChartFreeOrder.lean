import SchubertSandwich.Paper.ConditionalTargetCharts
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Canonical binary coordinate labels for a chart and its radial faces -/

namespace Sandwich

local notation "d[" n "]" => (2 * (n * n))

/-- The whole chart has all coordinates, and a face removes its one fixed coordinate. -/
def TargetChart.freeCount {n : ℕ} (c : TargetChart n) : ℕ :=
  match c.face with | none => d[n] | some _ => d[n] - 1

/-- The free chart coordinates never outnumber all source coordinates. -/
theorem TargetChart.freeCount_le {n : ℕ} (c : TargetChart n) : c.freeCount ≤ d[n] := by
  unfold TargetChart.freeCount
  split
  · rfl
  · exact Nat.sub_le _ _

/-- The chart coordinates are read in index order, skipping the fixed coordinate of a face. -/
def TargetChart.freeOrder {n : ℕ} (c : TargetChart n) : c.Free ≃ Fin c.freeCount := by
  cases c with
  | mk negative face =>
    cases face with
    | none =>
      change (TargetChart.mk negative none).Free ≃ Fin d[n]
      exact {
        toFun := Subtype.val
        invFun := fun i => ⟨i, by simp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    | some face =>
      let p := face.1.val
      have hd : d[n] - 1 + 1 = d[n] := by have h := p.isLt; omega
      let e : Fin d[n] ≃ Fin (d[n] - 1 + 1) := finCongr hd.symm
      let ep := e p
      let into : (TargetChart.mk negative (some face)).Free ≃
          {i : Fin (d[n] - 1 + 1) // i ≠ ep} := {
        toFun i := ⟨e i.val, fun h => i.property face (by simp) (e.injective h)⟩
        invFun i := ⟨e.symm i.val, by
          intro f hf h
          change f ∈ (some face : Option _) at hf
          have he : face = f := by simpa using hf
          subst f
          apply i.property
          have heq : e.symm i.val = p := h
          exact (e.apply_symm_apply i.val).symm.trans (congrArg e heq)⟩
        left_inv i := Subtype.ext (e.symm_apply_apply i.val)
        right_inv i := Subtype.ext (e.apply_symm_apply i.val) }
      exact into.trans (finSuccAboveEquiv ep).symm

end Sandwich
