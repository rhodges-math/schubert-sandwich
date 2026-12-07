import SchubertSandwich.Permanents.CircuitCookLevinTerms
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Consecutive indices for a configuration layer

A layer lists states, heads, and cell symbols in that order. The tape and
position ranges are fixed, so reference indices are mixed-radix numbers.
-/

namespace Permanents

open Complexity Complexity.SAT Tableau

/-- The finite state, head or cell slot in a bounded configuration. -/
abbrev CircuitSignalSlot (Q : Type) (positions : ℕ) :=
  Q ⊕ ((Fin 3 × Fin positions) ⊕ (Fin 3 × Fin positions × Fin 4))

/-- The number of configuration signals in a layer. -/
def circuitSignalCount (machine : NTM 1) (positions : ℕ) : ℕ :=
  Fintype.card machine.Q + (3 * positions + 3 * (positions * 4))

private def CircuitSignalSlot.ofSignal {Q : Type} {width : ℕ} (s : CircuitSignal Q)
    (h : s.inWindow width) : CircuitSignalSlot Q width :=
  match s, h with
  | .state q, _ => .inl q
  | .head tape position, h => .inr (.inl (tape, ⟨position, h⟩))
  | .cell tape position symbol, h =>
      .inr (.inr (tape, ⟨position, h⟩, ⟨symIdx symbol, symIdx_lt symbol⟩))

private def CircuitSignalSlot.decode {Q : Type} {width : ℕ} :
    CircuitSignalSlot Q width → CircuitSignal Q
  | .inl q => .state q
  | .inr (.inl (tape, position)) => .head tape position.val
  | .inr (.inr (tape, position, symbol)) => .cell tape position.val (circuitSymbolOfIndex symbol)

private theorem CircuitSignalSlot.decode_ofSignal {Q : Type} {width : ℕ} (s : CircuitSignal Q)
    (h : s.inWindow width) : (CircuitSignalSlot.ofSignal s h).decode = s := by
  cases s with
  | state => rfl
  | head => rfl
  | cell tape position symbol =>
      simp only [CircuitSignalSlot.ofSignal, CircuitSignalSlot.decode, circuitSymbolOfIndex_symIdx]

private theorem CircuitSignalSlot.decode_inWindow {Q : Type} {width : ℕ}
    (slot : CircuitSignalSlot Q width) : slot.decode.inWindow width := by
  rcases slot with q | ⟨tape, position⟩ | ⟨tape, position, symbol⟩
  · trivial
  · exact position.isLt
  · exact position.isLt

private noncomputable def circuitSignalEquiv (machine : NTM 1) (width : ℕ) :
    CircuitSignalSlot machine.Q width ≃ Fin (circuitSignalCount machine width) :=
  let cell : Fin 3 × Fin width × Fin 4 ≃ Fin (3 * (width * 4)) :=
    (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv
  let tape : (Fin 3 × Fin width) ⊕ (Fin 3 × Fin width × Fin 4) ≃
      Fin (3 * width + 3 * (width * 4)) :=
    (Equiv.sumCongr finProdFinEquiv cell).trans finSumFinEquiv
  (Equiv.sumCongr (Fintype.equivFin machine.Q) tape).trans finSumFinEquiv

/-- Decode a signal position in a bounded configuration layer. -/
noncomputable def circuitSignalOfIndex (machine : NTM 1) (width : ℕ)
    (index : Fin (circuitSignalCount machine width)) : CircuitSignal machine.Q :=
  ((circuitSignalEquiv machine width).symm index).decode

/-- Position of a bounded signal within a layer. -/
noncomputable def circuitSignalIndex (machine : NTM 1) (width : ℕ)
    (s : CircuitSignal machine.Q) : ℕ := by
  classical
  exact if h : s.inWindow width then (circuitSignalEquiv machine width
    (CircuitSignalSlot.ofSignal s h)).val else 0

/-- Every indexed signal belongs to the stated tape window. -/
theorem circuitSignalOfIndex_inWindow (machine : NTM 1) (width : ℕ)
    (index : Fin (circuitSignalCount machine width)) :
    (circuitSignalOfIndex machine width index).inWindow width :=
  CircuitSignalSlot.decode_inWindow _

/-- A bounded signal has a valid index in the configuration layer. -/
theorem circuitSignalIndex_lt (machine : NTM 1) (width : ℕ) (s : CircuitSignal machine.Q)
    (h : s.inWindow width) :
    circuitSignalIndex machine width s < circuitSignalCount machine width := by
  unfold circuitSignalIndex
  rw [dite_eq_left h]
  exact Fin.isLt _

/-- Decoding the index of a bounded signal recovers the signal. -/
theorem circuitSignalOfIndex_index (machine : NTM 1) (width : ℕ) (s : CircuitSignal machine.Q)
    (h : s.inWindow width) :
    circuitSignalOfIndex machine width
      ⟨circuitSignalIndex machine width s, circuitSignalIndex_lt machine width s h⟩ = s := by
  have heq : (⟨circuitSignalIndex machine width s, circuitSignalIndex_lt machine width s h⟩ :
      Fin (circuitSignalCount machine width)) =
      circuitSignalEquiv machine width (CircuitSignalSlot.ofSignal s h) := by
    apply Fin.ext
    exact dite_eq_left h
  rw [heq, circuitSignalOfIndex, Equiv.symm_apply_apply, CircuitSignalSlot.decode_ofSignal]

/-- States occupy the first slots, in the machine's control-state order. -/
theorem circuitSignalIndex_state (machine : NTM 1) (width : ℕ) (q : machine.Q) :
    circuitSignalIndex machine width (.state q) = stateIdx machine q := by
  unfold circuitSignalIndex
  rw [dite_eq_left (show (CircuitSignal.state q).inWindow width from trivial)]
  rfl

/-- Head slots are indexed by tape and then position. -/
theorem circuitSignalIndex_head (machine : NTM 1) (width : ℕ)
    (tape : Fin 3) (position : ℕ) (h : position < width) :
    circuitSignalIndex machine width (.head tape position) =
      Fintype.card machine.Q + (position + width * tape.val) := by
  unfold circuitSignalIndex
  rw [dite_eq_left (show (CircuitSignal.head (Q := machine.Q) tape position).inWindow width from h)]
  rfl

/-- Cell slots are indexed by tape, position, and symbol. -/
theorem circuitSignalIndex_cell (machine : NTM 1) (width : ℕ)
    (tape : Fin 3) (position : ℕ) (symbol : Γ) (h : position < width) :
    circuitSignalIndex machine width (.cell tape position symbol) =
      Fintype.card machine.Q + (3 * width +
        (symIdx symbol + 4 * position + (width * 4) * tape.val)) := by
  unfold circuitSignalIndex
  rw [dite_eq_left (show
    (CircuitSignal.cell (Q := machine.Q) tape position symbol).inWindow width from h)]
  rfl

/-- A state slot decodes to the control state with that index. -/
theorem circuitSignalOfIndex_state (machine : NTM 1) (width : ℕ)
    (index : Fin (circuitSignalCount machine width)) (h : index.val < Fintype.card machine.Q) :
    circuitSignalOfIndex machine width index =
      .state ((Fintype.equivFin machine.Q).symm ⟨index.val, h⟩) := by
  let field : Fin (Fintype.card machine.Q) := ⟨index.val, h⟩
  have hi : index = Fin.castAdd (3 * width + 3 * (width * 4)) field := Fin.ext rfl
  let q := (Fintype.equivFin machine.Q).symm field
  change circuitSignalOfIndex machine width index = .state q
  have hq : circuitSignalEquiv machine width (.inl q) = index := by
    change Fin.castAdd (3 * width + 3 * (width * 4)) (Fintype.equivFin machine.Q q) = index
    rw [show Fintype.equivFin machine.Q q = field from Equiv.apply_symm_apply _ _]
    exact hi.symm
  rw [circuitSignalOfIndex, ← hq, Equiv.symm_apply_apply]
  rfl

/-- A head slot decodes by quotient and remainder within the head segment. -/
theorem circuitSignalOfIndex_head (machine : NTM 1) (width : ℕ)
    (index : Fin (circuitSignalCount machine width)) (hstate : Fintype.card machine.Q ≤ index.val)
    (hhead : index.val < Fintype.card machine.Q + 3 * width) :
    ∃ tape : Fin 3, ∃ position : Fin width,
      circuitSignalOfIndex machine width index = .head tape position.val ∧
      tape.val = (index.val - Fintype.card machine.Q) / width ∧
      position.val = (index.val - Fintype.card machine.Q) % width := by
  let ord : Fin (3 * width) := ⟨index.val - Fintype.card machine.Q, by omega⟩
  let fields := (finProdFinEquiv (m := 3) (n := width)).symm ord
  refine ⟨fields.1, fields.2, ?_, rfl, rfl⟩
  have hi : index = Fin.natAdd (Fintype.card machine.Q)
      (Fin.castAdd (3 * (width * 4)) ord) := by
    apply Fin.ext
    change index.val = Fintype.card machine.Q + (index.val - Fintype.card machine.Q)
    omega
  have hf : circuitSignalEquiv machine width (.inr (.inl fields)) = index := by
    change Fin.natAdd (Fintype.card machine.Q)
      (Fin.castAdd (3 * (width * 4)) (finProdFinEquiv fields)) = index
    rw [show finProdFinEquiv fields = ord from Equiv.apply_symm_apply _ _]
    exact hi.symm
  rw [circuitSignalOfIndex, ← hf, Equiv.symm_apply_apply]
  rfl

/-- A cell slot decodes by the tape, position and symbol radices. -/
theorem circuitSignalOfIndex_cell (machine : NTM 1) (width : ℕ)
    (index : Fin (circuitSignalCount machine width))
    (hcell : Fintype.card machine.Q + 3 * width ≤ index.val) :
    let offset := index.val - Fintype.card machine.Q - 3 * width
    ∃ tape : Fin 3, ∃ position : Fin width, ∃ symbol : Fin 4,
      circuitSignalOfIndex machine width index =
        .cell tape position.val (circuitSymbolOfIndex symbol) ∧
      tape.val = offset / (width * 4) ∧
      position.val = offset % (width * 4) / 4 ∧
      symbol.val = offset % (width * 4) % 4 := by
  have hwide := index.isLt
  unfold circuitSignalCount at hwide
  let ord : Fin (3 * (width * 4)) := ⟨index.val - Fintype.card machine.Q - 3 * width, by omega⟩
  let fields := (finProdFinEquiv (m := 3) (n := width * 4)).symm ord
  let cell := (finProdFinEquiv (m := width) (n := 4)).symm fields.2
  refine ⟨fields.1, cell.1, cell.2, ?_, rfl, rfl, rfl⟩
  have hi : index = Fin.natAdd (Fintype.card machine.Q) (Fin.natAdd (3 * width) ord) := by
    apply Fin.ext
    change index.val = Fintype.card machine.Q +
      (3 * width + (index.val - Fintype.card machine.Q - 3 * width))
    omega
  have hf : circuitSignalEquiv machine width (.inr (.inr (fields.1, cell.1, cell.2))) = index := by
    change Fin.natAdd (Fintype.card machine.Q) (Fin.natAdd (3 * width)
      (finProdFinEquiv (fields.1, finProdFinEquiv cell))) = index
    rw [show finProdFinEquiv cell = fields.2 from Equiv.apply_symm_apply _ _]
    change Fin.natAdd (Fintype.card machine.Q)
      (Fin.natAdd (3 * width) (finProdFinEquiv fields)) = index
    rw [show finProdFinEquiv fields = ord from Equiv.apply_symm_apply _ _]
    exact hi.symm
  rw [circuitSignalOfIndex, ← hf, Equiv.symm_apply_apply]
  rfl

end Permanents
