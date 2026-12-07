import SchubertSandwich.RelativizedClasses.CircuitIteration.WindowTransition

/-! # Joint head addresses and fixed control-table indices -/

namespace RelativizedClasses.CircuitIteration

open Complexity

/-- Store successive head positions as successive base-width digits. -/
def packHeadDigits {width : ℕ} : {tapes : ℕ} → (Fin tapes → Fin width) → ℕ
  | 0, _ => 0
  | tapes + 1, head => (head 0).val + width * packHeadDigits (fun i : Fin tapes => head i.succ)

/-- The joint address lies in a window of width to the number of tapes. -/
theorem packHeadDigits_lt {width : ℕ}
    {tapes : ℕ} (head : Fin tapes → Fin width) : packHeadDigits head < width ^ tapes := by
  induction tapes with
  | zero => exact Nat.zero_lt_one
  | succ tapes ih =>
    have hi := ih (fun i : Fin tapes => head i.succ)
    have ht := (head 0).isLt
    have hm : width * (packHeadDigits (fun i : Fin tapes => head i.succ) + 1) ≤
        width * width ^ tapes := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt hi)
    rw [Nat.mul_add, Nat.mul_one] at hm
    rw [packHeadDigits, pow_succ']
    omega

/-- The original head address is its corresponding base-width digit. -/
theorem packHeadDigits_read {width : ℕ} (hwidth : 0 < width)
    {tapes : ℕ} (head : Fin tapes → Fin width) (i : Fin tapes) :
    packHeadDigits head / width ^ i.val % width = (head i).val := by
  induction tapes with
  | zero => exact Fin.elim0 i
  | succ tapes ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change ((head 0).val + width * packHeadDigits (fun j : Fin tapes => head j.succ)) /
        width ^ 0 % width = (head 0).val
      rw [pow_zero, Nat.div_one, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (head 0).isLt]
    · change ((head 0).val + width * packHeadDigits (fun i : Fin tapes => head i.succ)) /
        width ^ (j.val + 1) % width = (head j.succ).val
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_comm (head 0).val,
        Nat.mul_add_div hwidth, Nat.div_eq_of_lt (head 0).isLt, Nat.add_zero]
      exact ih (fun i : Fin tapes => head i.succ) j

/-- The fixed number of control state and read symbol tuples for a machine. -/
def readTupleCount {k : ℕ} (M : TM k) : ℕ := Fintype.card (ReadTuple M)

/-- A fixed enumeration of the transducer's entire finite control table. -/
noncomputable def readTupleIndex {k : ℕ} (M : TM k) : ReadTuple M ≃ Fin (readTupleCount M) :=
  Fintype.equivFin _

/-- Read a control tuple, using a halted blank row at out-of-range addresses. -/
noncomputable def controlTupleAt {k : ℕ} (M : TM k) (i : ℕ) : ReadTuple M :=
  if h : i < readTupleCount M then (readTupleIndex M).symm ⟨i, h⟩
  else ⟨M.qhalt, fun _ => Γ.blank⟩

/-- The candidate table consists of every finite read tuple and joint head address. -/
def candidateCount {k : ℕ} (M : TM k) (width : ℕ) : ℕ :=
  readTupleCount M * width ^ (k + 2)

/-- The finite read tuple for a candidate row. -/
noncomputable def candidateRead {k : ℕ} (M : TM k) (width row : ℕ) : ReadTuple M :=
  controlTupleAt M (row / width ^ (k + 2))

/-- The head position of one tape in a candidate row. -/
def candidateHead (k width row tape : ℕ) : ℕ :=
  (row % width ^ (k + 2)) / width ^ tape % width

/-- Each control and head assignment occurs at an explicit candidate index. -/
theorem candidate_exists {k : ℕ} (M : TM k) (width : ℕ) (hw : 0 < width)
    (read : ReadTuple M) (heads : Fin (k + 2) → Fin width) :
    ∃ row < candidateCount M width, candidateRead M width row = read ∧
      ∀ t : Fin (k + 2), candidateHead k width row t.val = (heads t).val := by
  let r := (readTupleIndex M read).val
  let h := packHeadDigits heads
  let b := width ^ (k + 2)
  let row := b * r + h
  have hr : r < readTupleCount M := (readTupleIndex M read).isLt
  have hh : h < b := packHeadDigits_lt heads
  have hb : 0 < b := Nat.pow_pos hw
  have high : row / b = r := by
    simp only [row, Nat.mul_add_div hb, Nat.div_eq_of_lt hh, Nat.add_zero]
  have low : row % b = h := by
    simp only [row, Nat.mul_add_mod, Nat.mod_eq_of_lt hh]
  refine ⟨row, ?_, ?_, fun t => ?_⟩
  · unfold candidateCount
    have hbelow : b * (r + 1) ≤ b * readTupleCount M := Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm b (readTupleCount M)] at hbelow
    exact (Nat.add_lt_add_left hh (b * r)).trans_le hbelow
  · change controlTupleAt M (row / b) = _
    rw [high, controlTupleAt, dite_eq_left hr]
    exact (readTupleIndex M).symm_apply_apply read
  · change ((row % b) / width ^ t.val) % width = _
    rw [low]
    exact packHeadDigits_read hw heads t

/-- A numeric address for the control-state component. -/
def controlWire (state : ℕ) : ℕ := 1 + state

/-- Numeric address of a head bit or symbol bit at a fixed tape cell. -/
def cellWire (states width tape cell bit : ℕ) : ℕ :=
  1 + states + (bit + 3 * (cell + width * tape))

/-- The arithmetic address agrees with the control wire. -/
theorem windowPortEquiv_control (k states width : ℕ) (state : Fin states) :
    ((windowPortEquiv k states width) (.inr (.inl state))).val = controlWire state.val := rfl

/-- The arithmetic address agrees with the tape or symbol wire. -/
theorem windowPortEquiv_cell (k states width : ℕ) (tape : Fin (k + 2)) (cell : Fin width)
    (bit : Fin 3) :
    ((windowPortEquiv k states width) (.inr (.inr ((tape, cell), bit)))).val =
      cellWire states width tape.val cell.val bit.val := by
  unfold windowPortEquiv cellWire
  change 1 + (states + (bit.val + 3 * (cell.val + width * tape.val))) = _
  omega

end RelativizedClasses.CircuitIteration
