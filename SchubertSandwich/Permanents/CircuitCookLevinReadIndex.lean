import SchubertSandwich.Permanents.CircuitCookLevinRead
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! # Mixed-radix ordering of read tuples

The state is followed by the three head positions and the three scanned
symbols. All six tape fields can be recovered by quotient and remainder.
-/

namespace Permanents

open Complexity Complexity.SAT Tableau

/-- The four tape symbols in the order used by the verifier tableau. -/
def circuitSymbolOfIndex (i : Fin 4) : Γ :=
  ![Γ.zero, Γ.one, Γ.blank, Γ.start] i

/-- A tape symbol is recovered from its table index. -/
theorem circuitSymbolOfIndex_symIdx (s : Γ) :
    circuitSymbolOfIndex ⟨symIdx s, symIdx_lt s⟩ = s := by
  cases s <;> rfl

private def circuitSymbolEquiv : Γ ≃ Fin 4 where
  toFun s := ⟨symIdx s, symIdx_lt s⟩
  invFun := circuitSymbolOfIndex
  left_inv := circuitSymbolOfIndex_symIdx
  right_inv := by intro index; fin_cases index <;> rfl

private def circuitTupleEquiv (α : Type) : (Fin 3 → α) ≃ α × α × α where
  toFun f := (f 0, f 1, f 2)
  invFun tuple := ![tuple.1, tuple.2.1, tuple.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv tuple := by rcases tuple with ⟨_, _, _⟩; rfl

private def circuitTripleFinEquiv (width : ℕ) :
    (Fin 3 → Fin width) ≃ Fin (width * (width * width)) :=
  (circuitTupleEquiv _).trans
    ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv)

/-- The number of read tuples at every transition layer. -/
def circuitReadCount (machine : NTM 1) (width : ℕ) : ℕ :=
  Fintype.card machine.Q * ((width * (width * width)) * (4 * (4 * 4)))

private def circuitReadFields (machine : NTM 1) (width : ℕ) :
    CircuitRead machine.Q width ≃ machine.Q × (Fin 3 → Fin width) × (Fin 3 → Γ) where
  toFun r := (r.state, r.position, r.symbol)
  invFun fields := ⟨fields.1, fields.2.1, fields.2.2⟩
  left_inv r := by cases r; rfl
  right_inv fields := by rcases fields with ⟨_, _, _⟩; rfl

private noncomputable def circuitReadEquiv (machine : NTM 1) (width : ℕ) :
    CircuitRead machine.Q width ≃ Fin (circuitReadCount machine width) :=
  let symbols := (Equiv.arrowCongr (Equiv.refl (Fin 3)) circuitSymbolEquiv).trans
    (circuitTripleFinEquiv 4)
  let tapeFields := (Equiv.prodCongr (circuitTripleFinEquiv width) symbols).trans finProdFinEquiv
  (circuitReadFields machine width).trans
    ((Equiv.prodCongr (Fintype.equivFin machine.Q) tapeFields).trans finProdFinEquiv)

/-- Decode one read tuple from its position in the layer. -/
noncomputable def circuitReadOfIndex (machine : NTM 1) (width : ℕ)
    (index : Fin (circuitReadCount machine width)) : CircuitRead machine.Q width :=
  (circuitReadEquiv machine width).symm index

/-- The read tuples are visited in consecutive mixed-radix order. -/
noncomputable def circuitReads (machine : NTM 1) (width : ℕ) :
    List (CircuitRead machine.Q width) :=
  List.ofFn (circuitReadOfIndex machine width)

/-- Every read tuple occurs in the finite enumeration. -/
theorem mem_circuitReads (machine : NTM 1) (width : ℕ) (r : CircuitRead machine.Q width) :
    r ∈ circuitReads machine width := by
  exact List.mem_ofFn.mpr ⟨circuitReadEquiv machine width r,
    (circuitReadEquiv machine width).symm_apply_apply _⟩

/-- The read enumeration has the expected product of state, position, and symbol counts. -/
theorem circuitReads_length (machine : NTM 1) (width : ℕ) :
    (circuitReads machine width).length = circuitReadCount machine width :=
  List.length_ofFn

/-- Decode the position of one digit in a packed triple. -/
def circuitTripleDigit (radix packed : ℕ) (tape : Fin 3) : ℕ :=
  if tape = 0 then packed / (radix * radix)
  else if tape = 1 then packed % (radix * radix) / radix
  else packed % (radix * radix) % radix

/-- Read the state index of a packed local transition tuple. -/
def circuitReadStateCode (width index : ℕ) : ℕ :=
  index / ((width * (width * width)) * (4 * (4 * 4)))

/-- Read one head position of a packed local transition tuple. -/
def circuitReadPositionCode (width index : ℕ) (tape : Fin 3) : ℕ :=
  let tapeCode := index % ((width * (width * width)) * (4 * (4 * 4)))
  circuitTripleDigit width (tapeCode / (4 * (4 * 4))) tape

/-- Read one scanned symbol index of a packed local transition tuple. -/
def circuitReadSymbolCode (width index : ℕ) (tape : Fin 3) : ℕ :=
  let tapeCode := index % ((width * (width * width)) * (4 * (4 * 4)))
  circuitTripleDigit 4 (tapeCode % (4 * (4 * 4))) tape

/-- The arithmetic state field agrees with the finite equivalence. -/
theorem circuitReadOfIndex_state (machine : NTM 1) (width : ℕ)
    (index : Fin (circuitReadCount machine width)) :
    stateIdx machine (circuitReadOfIndex machine width index).state =
      circuitReadStateCode width index.val := by
  let state : Fin (Fintype.card machine.Q) := index.divNat
  change (Fintype.equivFin machine.Q ((Fintype.equivFin machine.Q).symm state)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The arithmetic head fields agree with the finite equivalence. -/
theorem circuitReadOfIndex_position (machine : NTM 1) (width : ℕ)
    (index : Fin (circuitReadCount machine width)) (tape : Fin 3) :
    ((circuitReadOfIndex machine width index).position tape).val =
      circuitReadPositionCode width index.val tape := by
  fin_cases tape <;> rfl

/-- The arithmetic symbol fields agree with the finite equivalence. -/
theorem circuitReadOfIndex_symbol (machine : NTM 1) (width : ℕ)
    (index : Fin (circuitReadCount machine width)) (tape : Fin 3) :
    symIdx ((circuitReadOfIndex machine width index).symbol tape) =
      circuitReadSymbolCode width index.val tape := by
  have h (i : Fin 4) : symIdx (circuitSymbolOfIndex i) = i.val :=
    congrArg Fin.val (circuitSymbolEquiv.apply_symm_apply i)
  fin_cases tape
  · exact h _
  · exact h _
  · exact h _

end Permanents
