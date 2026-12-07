import SchubertSandwich.RelativizedClasses.IndexedParallel
import Mathlib.Data.List.Range

/-! # A uniform layered circuit for a matrix of signed literal terms -/

namespace RelativizedClasses.CircuitIteration

/-- A constant bit or a signed reference into the original inputs. -/
inductive InputBit
  | value (b : Bool)
  | literal (negative : Bool) (index : ℕ)

/-- An invalid reference has value false. -/
def InputBit.eval {n : ℕ} (input : Fin n → Bool) : InputBit → Bool
  | .value b => b
  | .literal negative index =>
    if h : index < n then xor (input ⟨index, h⟩) negative else false

/-- Store literal inputs and their complements, two constants, then all term accumulators. -/
def dnfScratchBase (n : ℕ) : ℕ := 2 * n + 2

/-- There is one auxiliary wire for each output and candidate term. -/
def dnfWidth (n rows : ℕ) : ℕ := dnfScratchBase n + n * rows

/-- The address of the accumulator for this term of this output. -/
def dnfTermWire (n rows output term : ℕ) : ℕ :=
  dnfScratchBase n + (output * rows + term)

/-- The input addresses of the literals are independent of the current layer. -/
def dnfLiteralWire (n : ℕ) : InputBit → ℕ
  | .value b => 2 * n + if b then 1 else 0
  | .literal negative i =>
    if i < n then (if negative then n else 0) + i else 2 * n

private theorem dnfWidth_pos (n rows : ℕ) : 0 < dnfWidth n rows := by
  unfold dnfWidth dnfScratchBase
  omega

/-- Clip machine-internal operands so the circuit descriptor is total. -/
def dnfWire (n rows i : ℕ) : Fin (dnfWidth n rows) :=
  ⟨min i (dnfWidth n rows - 1), by
    have hp := dnfWidth_pos n rows
    have hm := min_le_right i (dnfWidth n rows - 1)
    omega⟩

private theorem dnfWire_val {n rows i : ℕ} (hi : i < dnfWidth n rows) :
    (dnfWire n rows i).val = i := by
  unfold dnfWire
  exact min_eq_left (by omega)

private theorem dnfWire_fin {n rows : ℕ} (i : Fin (dnfWidth n rows)) :
    dnfWire n rows i.val = i := Fin.ext (dnfWire_val i.isLt)

private theorem dnfTermWire_lt {n rows p r : ℕ} (hp : p < n) (hr : r < rows) :
    dnfTermWire n rows p r < dnfWidth n rows := by
  unfold dnfTermWire dnfWidth
  have hb : (p + 1) * rows ≤ n * rows := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hb
  omega

private theorem dnfLiteralWire_lt (n : ℕ) (lit : InputBit) :
    dnfLiteralWire n lit < dnfScratchBase n := by
  cases lit with
  | value b => cases b <;> simp [dnfLiteralWire, dnfScratchBase]
  | literal negative i =>
    by_cases hi : i < n
    · cases negative <;> simp [dnfLiteralWire, dnfScratchBase, hi] <;> omega
    · simp [dnfLiteralWire, dnfScratchBase, hi]

/-- The first layer loads complements and constants and starts every term at true.
The next block of layers conjoins the selected literals. The last block disjoins terms. -/
def dnfGate (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (layer : ℕ) (i : Fin (dnfWidth n rows)) : ParallelBitGate (dnfWidth n rows) :=
  if layer = 0 then
    if i.val < n then .copy i
    else if i.val < 2 * n then .neg (dnfWire n rows (i.val - n))
    else .constant (i.val ≠ 2 * n)
  else if layer ≤ slots then
    if i.val < dnfScratchBase n then .copy i
    else
      let offset := i.val - dnfScratchBase n
      let ref := lit (offset / rows) (offset % rows) (layer - 1)
      .conj i (dnfWire n rows (dnfLiteralWire n ref))
  else if layer = slots + 1 then
    if i.val < n then .constant false else .copy i
  else
    if i.val < n then .disj i (dnfWire n rows (dnfTermWire n rows i.val (layer - (slots + 2))))
    else .copy i

/-- Evaluate a separate DNF for every output coordinate in parallel. -/
abbrev dnfCircuit (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit) : ParallelBitCircuit where
  literalCount := n
  resultCount := n
  depth := slots + 2 + rows
  width := dnfWidth n rows
  literalCount_le := by unfold dnfWidth dnfScratchBase; omega
  resultCount_le := by unfold dnfWidth dnfScratchBase; omega
  gate layer wire := dnfGate n rows slots lit layer.val wire

private theorem dnfLayer_step (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit) (input : Fin n → Bool)
    {i : ℕ} (hi : i < slots + 2 + rows) (j : Fin (dnfWidth n rows)) :
    (dnfCircuit n rows slots lit).layer input (i + 1) j =
      (dnfGate n rows slots lit i j).eval ((dnfCircuit n rows slots lit).layer input i) := by
  rw [ParallelBitCircuit.layer.eq_def]
  exact dite_eq_left hi

private theorem dnfLiteral_loaded (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (input : Fin n → Bool) (b : InputBit) :
    (dnfCircuit n rows slots lit).layer input 1
      (dnfWire n rows (dnfLiteralWire n b)) = b.eval input := by
  have hb := dnfLiteralWire_lt n b
  have hw : dnfLiteralWire n b < dnfWidth n rows :=
    hb.trans_le (Nat.le_add_right _ _)
  have hf := dnfWire_val hw
  rw [show 1 = 0 + 1 from rfl, dnfLayer_step _ _ _ _ _ (by omega)]
  unfold dnfGate
  rw [ite_eq_left rfl, hf]
  cases b with
  | value v =>
    cases v <;> simp only [dnfLiteralWire, Bool.false_eq_true, ite_false, Nat.add_zero,
      ite_true, InputBit.eval]
    · rw [ite_eq_right (by omega : ¬2 * n < n), ite_eq_right (lt_irrefl _)]
      exact decide_eq_false (not_not_intro rfl)
    · rw [ite_eq_right (by omega : ¬2 * n + 1 < n),
        ite_eq_right (by omega : ¬2 * n + 1 < 2 * n)]
      exact decide_eq_true (by omega)
  | literal sign idx =>
    by_cases hi : idx < n
    · have hi' : idx < dnfWidth n rows := by unfold dnfWidth dnfScratchBase; omega
      cases sign
      · simp only [dnfLiteralWire, ite_eq_left hi, Bool.false_eq_true, ite_false, Nat.zero_add,
          ParallelBitGate.eval, ParallelBitCircuit.layer, InputBit.eval, dnfWire_val hi',
          dite_eq_left hi, Bool.xor_false]
      · simp only [dnfLiteralWire, ite_eq_left hi, ite_true, ite_eq_right (by omega : ¬n + idx < n),
          ite_eq_left (by omega : n + idx < 2 * n), Nat.add_sub_cancel_left,
          ParallelBitGate.eval, ParallelBitCircuit.layer, InputBit.eval, dnfWire_val hi',
          dite_eq_left hi, Bool.xor_true]
    · simp only [dnfLiteralWire, ite_eq_right hi, ite_eq_right (by omega : ¬2 * n < n),
        ite_eq_right (lt_irrefl (2 * n)), ParallelBitGate.eval, InputBit.eval, dite_eq_right hi]
      exact decide_eq_false (not_not_intro rfl)

private theorem dnfLiteral_held (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (input : Fin n → Bool) (b : InputBit) :
    ∀ j ≤ slots, (dnfCircuit n rows slots lit).layer input (1 + j)
        (dnfWire n rows (dnfLiteralWire n b)) = b.eval input := by
  intro j
  induction j with
  | zero => exact fun _ => dnfLiteral_loaded n rows slots lit input b
  | succ j ih =>
    intro hj
    have hlt := dnfLiteralWire_lt n b
    have hwire : dnfLiteralWire n b < dnfWidth n rows :=
      hlt.trans_le (Nat.le_add_right _ _)
    rw [Nat.add_succ, dnfLayer_step _ _ _ _ _ (by omega), dnfGate,
      ite_eq_right (by omega : 1 + j ≠ 0), ite_eq_left (by omega : 1 + j ≤ slots),
      ite_eq_left (by rw [dnfWire_val hwire]; exact hlt)]
    exact ih (by omega)

private theorem dnfTerm_gate_index (n rows p r : ℕ) (hr : r < rows) :
    (dnfTermWire n rows p r - dnfScratchBase n) / rows = p ∧
    (dnfTermWire n rows p r - dnfScratchBase n) % rows = r := by
  rw [dnfTermWire, Nat.add_sub_cancel_left, Nat.mul_comm p rows,
    Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hr]
  exact ⟨rfl, rfl⟩

private theorem dnfTerm_held (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (input : Fin n → Bool) {p r : ℕ} (hp : p < n) (hr : r < rows) :
    ∀ j ≤ slots, (dnfCircuit n rows slots lit).layer input (1 + j)
      (dnfWire n rows (dnfTermWire n rows p r)) =
      (List.range j).all (fun s => (lit p r s).eval input) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hpos : dnfScratchBase n ≤ dnfTermWire n rows p r := Nat.le_add_right _ _
    rw [Nat.add_zero, show 1 = 0 + 1 from rfl, dnfLayer_step _ _ _ _ _ (by omega), dnfGate,
      ite_eq_left rfl, dnfWire_val (dnfTermWire_lt hp hr),
      ite_eq_right (by unfold dnfScratchBase at hpos; omega : ¬dnfTermWire n rows p r < n),
      ite_eq_right (by unfold dnfScratchBase at hpos; omega : ¬dnfTermWire n rows p r < 2 * n)]
    have hne : dnfTermWire n rows p r ≠ 2 * n := by unfold dnfScratchBase at hpos; omega
    change decide (dnfTermWire n rows p r ≠ 2 * n) = true
    exact decide_eq_true hne
  | succ j ih =>
    intro hj
    have hpos : dnfScratchBase n ≤ dnfTermWire n rows p r := Nat.le_add_right _ _
    rw [Nat.add_succ, dnfLayer_step _ _ _ _ _ (by omega), dnfGate,
      ite_eq_right (by omega : 1 + j ≠ 0), ite_eq_left (by omega : 1 + j ≤ slots),
      ite_eq_right (by rw [dnfWire_val (dnfTermWire_lt hp hr)]; omega)]
    simp only [ParallelBitGate.eval]
    have hidx := dnfTerm_gate_index n rows p r hr
    rw [dnfWire_val (dnfTermWire_lt hp hr), hidx.1, hidx.2, Nat.add_sub_cancel_left,
      dnfLiteral_held _ _ _ _ _ _ _ (by omega), ih (by omega), List.range_succ, List.all_append]
    simp only [List.all_cons, List.all_nil, Bool.and_true]

private theorem dnf_term_after_slots (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (input : Fin n → Bool) {p r : ℕ} (hp : p < n) (hr : r < rows) :
    ∀ j ≤ rows, (dnfCircuit n rows slots lit).layer input (slots + 2 + j)
      (dnfWire n rows (dnfTermWire n rows p r)) =
      (List.range slots).all (fun s => (lit p r s).eval input) := by
  have hpos : 2 * n + 2 ≤ dnfTermWire n rows p r := by
    unfold dnfTermWire dnfScratchBase
    omega
  have hlarge : ¬(dnfWire n rows (dnfTermWire n rows p r)).val < n := by
    rw [dnfWire_val (dnfTermWire_lt hp hr)]
    omega
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.add_zero, show slots + 2 = slots + 1 + 1 by omega,
      dnfLayer_step _ _ _ _ _ (by omega), dnfGate, ite_eq_right (by omega : slots + 1 ≠ 0),
      ite_eq_right (by omega : ¬slots + 1 ≤ slots), ite_eq_left rfl, ite_eq_right hlarge,
      Nat.add_comm slots 1]
    exact dnfTerm_held n rows slots lit input hp hr slots le_rfl
  | succ j ih =>
    intro hj
    rw [Nat.add_succ, dnfLayer_step _ _ _ _ _ (by omega), dnfGate,
      ite_eq_right (by omega : slots + 2 + j ≠ 0), ite_eq_right (by omega : ¬slots + 2 + j ≤ slots),
      ite_eq_right (by omega : slots + 2 + j ≠ slots + 1), ite_eq_right hlarge]
    exact ih (by omega)

private theorem dnf_output_partial (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (input : Fin n → Bool) (p : Fin n) :
    ∀ j ≤ rows, (dnfCircuit n rows slots lit).layer input (slots + 2 + j)
      (Fin.castLE (dnfCircuit n rows slots lit).resultCount_le p) =
      (List.range j).any (fun r =>
        (List.range slots).all (fun s => (lit p.val r s).eval input)) := by
  have hp : (Fin.castLE (dnfCircuit n rows slots lit).resultCount_le p).val < n := p.isLt
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.add_zero, show slots + 2 = slots + 1 + 1 by omega,
      dnfLayer_step n rows slots lit input (i := slots + 1) (by omega), dnfGate,
      ite_eq_right (by omega : slots + 1 ≠ 0),
      ite_eq_right (by omega : ¬slots + 1 ≤ slots), ite_eq_left rfl, ite_eq_left hp]
    rfl
  | succ j ih =>
    intro hj
    rw [Nat.add_succ, dnfLayer_step n rows slots lit input (i := slots + 2 + j) (by omega),
      dnfGate, ite_eq_right (by omega : slots + 2 + j ≠ 0),
      ite_eq_right (by omega : ¬slots + 2 + j ≤ slots),
      ite_eq_right (by omega : slots + 2 + j ≠ slots + 1), ite_eq_left hp]
    simp only [ParallelBitGate.eval, Fin.val_castLE, Nat.add_sub_cancel_left]
    rw [ih (by omega), dnf_term_after_slots n rows slots lit input p.isLt (r := j) (by omega) j
      (by omega), List.range_succ, List.any_append]
    simp only [List.any_cons, List.any_nil, Bool.or_false]

/-- Each output is the disjunction of its terms, each a conjunction of the indexed literals. -/
theorem dnfCircuit_eval (n rows slots : ℕ) (lit : ℕ → ℕ → ℕ → InputBit)
    (input : Fin n → Bool) (p : Fin n) :
    (dnfCircuit n rows slots lit).eval input p =
      (List.range rows).any (fun r =>
        (List.range slots).all (fun s => (lit p.val r s).eval input)) :=
  dnf_output_partial n rows slots lit input p rows le_rfl

end RelativizedClasses.CircuitIteration
