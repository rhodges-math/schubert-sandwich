import SchubertSandwich.RelativizedClasses.ZimandHardness

/-! # Join ordinary producers to a circuit's fixed input ports -/

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- Substitute one earlier gate for each input port and renumber the previous local gates. -/
def OracleGate.useEarlier {m n prior after : ℕ}
    (ports : Fin n → Fin after) (localWires : Fin prior → Fin after) :
    OracleGate n prior → OracleGate m after
  | .input i => .conj (ports i) (ports i)
  | .constant b => .constant b
  | .neg i => .neg (localWires i)
  | .conj i j => .conj (localWires i) (localWires j)
  | .disj i j => .disj (localWires i) (localWires j)
  | .query wires => .query (wires.map localWires)

/-- The left gate keeps its old address. -/
abbrev OracleCircuit.leftPort {m n : ℕ} (left : OracleCircuit m) (right : OracleCircuit n) :
    Fin left.gateCount → Fin (left.gateCount + right.gateCount) :=
  Fin.castLE (Nat.le_add_right _ _)

/-- The right gate is addressed after the left gates. -/
abbrev OracleCircuit.rightPort {m n : ℕ} (left : OracleCircuit m) (right : OracleCircuit n)
    (i : Fin right.gateCount) : Fin (left.gateCount + right.gateCount) :=
  ⟨left.gateCount + i.val, Nat.add_lt_add_left i.isLt _⟩

/-- Keep the first circuit and feed its selected wires to the second circuit. -/
def OracleCircuit.splicedGate {m n : ℕ} (left : OracleCircuit m) (right : OracleCircuit n)
    (ports : Fin n → Fin left.gateCount) (i : Fin (left.gateCount + right.gateCount)) :
    OracleGate m i.val := by
  by_cases hi : i.val < left.gateCount
  · exact left.gate ⟨i.val, hi⟩
  let j : Fin right.gateCount := ⟨i.val - left.gateCount, by have := i.isLt; omega⟩
  let wire (a : Fin j.val) : Fin i.val := ⟨left.gateCount + a.val, by
    have ha : a.val < i.val - left.gateCount := a.isLt
    omega⟩
  exact (right.gate j).useEarlier (Fin.castLE (Nat.le_of_not_gt hi) ∘ ports) wire

/-- The two circuits share the produced bits. Each input port on the right costs one copy gate. -/
abbrev OracleCircuit.splice {m n : ℕ} (left : OracleCircuit m) (right : OracleCircuit n)
    (ports : Fin n → Fin left.gateCount) : OracleCircuit m where
  gateCount := left.gateCount + right.gateCount
  gate := left.splicedGate right ports
  output := left.rightPort right right.output

/-- The left half of a splice keeps its original gate. -/
theorem OracleCircuit.splicedGate_left {m n : ℕ} (left : OracleCircuit m)
    (right : OracleCircuit n) (ports : Fin n → Fin left.gateCount) (i : Fin left.gateCount) :
    (left.splice right ports).gate (left.leftPort right i) = left.gate i := by
  have hi : (left.leftPort right i).val < left.gateCount := i.isLt
  change left.splicedGate right ports (left.leftPort right i) = _
  unfold splicedGate
  rw [dite_eq_left hi]
  rfl

private def OracleCircuit.rightEarlier {m n : ℕ} (left : OracleCircuit m)
    (right : OracleCircuit n) (i : Fin right.gateCount) (j : Fin i.val) :
    Fin (left.rightPort right i).val :=
  ⟨left.gateCount + j.val, Nat.add_lt_add_left j.isLt _⟩

/-- The right half substitutes previously produced ports and shifts the local addresses. -/
theorem OracleCircuit.splicedGate_right {m n : ℕ} (left : OracleCircuit m)
    (right : OracleCircuit n) (ports : Fin n → Fin left.gateCount) (i : Fin right.gateCount) :
    (left.splice right ports).gate (left.rightPort right i) =
      (right.gate i).useEarlier
        (Fin.castLE (Nat.le_add_right left.gateCount i.val) ∘ ports) (left.rightEarlier
          right i) := by
  let k := left.rightPort right i
  have hi : ¬k.val < left.gateCount := by change ¬left.gateCount + i.val < left.gateCount; omega
  change left.splicedGate right ports k = _
  unfold splicedGate
  rw [dite_eq_right hi]
  let attach (j : Fin right.gateCount) (hbound : left.gateCount + j.val ≤ k.val) :
      OracleGate m k.val :=
    (right.gate j).useEarlier (Fin.castLE (Nat.le_of_not_gt hi) ∘ ports)
      (fun a => ⟨left.gateCount + a.val, (Nat.add_lt_add_left a.isLt _).trans_le hbound⟩)
  have attachEq {j j' : Fin right.gateCount} (eq : j = j')
      (h : left.gateCount + j.val ≤ k.val) (h' : left.gateCount + j'.val ≤ k.val) :
      attach j h = attach j' h' := by
    subst j'
    rfl
  refine attachEq (Fin.ext (Nat.add_sub_cancel_left _ _)) ?_ (by exact le_rfl)
  change left.gateCount + (k.val - left.gateCount) ≤ k.val
  exact (Nat.add_sub_of_le (Nat.le_of_not_gt hi)).le

/-- All gates producing the second circuit's inputs keep their values. -/
theorem OracleCircuit.evalGate_splice_left {m n : ℕ} (left : OracleCircuit m)
    (right : OracleCircuit n) (ports : Fin n → Fin left.gateCount)
    (Q : Language) (input : Fin m → Bool) (i : Fin left.gateCount) :
    (left.splice right ports).evalGate Q input (left.leftPort right i) =
      left.evalGate Q input i := by
  rw [OracleCircuit.evalGate.eq_def, left.splicedGate_left right ports]
  conv_rhs => rw [OracleCircuit.evalGate.eq_def]
  cases left.gate i with
  | input j => rfl
  | constant b => rfl
  | neg j =>
    exact congrArg (! ·) (left.evalGate_splice_left right ports Q input ⟨j.val,
      j.isLt.trans i.isLt⟩)
  | conj j k =>
    exact congrArg₂ (· && ·)
      (left.evalGate_splice_left right ports Q input ⟨j.val, j.isLt.trans i.isLt⟩)
      (left.evalGate_splice_left right ports Q input ⟨k.val, k.isLt.trans i.isLt⟩)
  | disj j k =>
    exact congrArg₂ (· || ·)
      (left.evalGate_splice_left right ports Q input ⟨j.val, j.isLt.trans i.isLt⟩)
      (left.evalGate_splice_left right ports Q input ⟨k.val, k.isLt.trans i.isLt⟩)
  | query wires =>
    dsimp only
    apply congrArg (fun word : List Bool => decide (word ∈ Q))
    apply List.map_congr_left
    intro j _
    exact left.evalGate_splice_left right ports Q input ⟨j.val, j.isLt.trans i.isLt⟩
termination_by i.val
decreasing_by all_goals exact Fin.isLt _

/-- Every gate on the right sees the single shared computation of its input word. -/
theorem OracleCircuit.evalGate_splice_right {m n : ℕ} (left : OracleCircuit m)
    (right : OracleCircuit n) (ports : Fin n → Fin left.gateCount)
    (Q : Language) (input : Fin m → Bool) (i : Fin right.gateCount) :
    (left.splice right ports).evalGate Q input (left.rightPort right i) =
      right.evalGate Q (fun j => left.evalGate Q input (ports j)) i := by
  rw [OracleCircuit.evalGate.eq_def, left.splicedGate_right right ports]
  conv_rhs => rw [OracleCircuit.evalGate.eq_def]
  cases right.gate i with
  | input j =>
    change ((left.splice right ports).evalGate Q input (left.leftPort right (ports j)) &&
      (left.splice right ports).evalGate Q input (left.leftPort right (ports j))) = _
    rw [left.evalGate_splice_left right ports Q input]
    exact Bool.and_self _
  | constant b => rfl
  | neg j =>
    exact congrArg (! ·) (left.evalGate_splice_right right ports Q input ⟨j.val,
      j.isLt.trans i.isLt⟩)
  | conj j k =>
    exact congrArg₂ (· && ·)
      (left.evalGate_splice_right right ports Q input ⟨j.val, j.isLt.trans i.isLt⟩)
      (left.evalGate_splice_right right ports Q input ⟨k.val, k.isLt.trans i.isLt⟩)
  | disj j k =>
    exact congrArg₂ (· || ·)
      (left.evalGate_splice_right right ports Q input ⟨j.val, j.isLt.trans i.isLt⟩)
      (left.evalGate_splice_right right ports Q input ⟨k.val, k.isLt.trans i.isLt⟩)
  | query wires =>
    dsimp only [OracleGate.useEarlier]
    apply congrArg (fun word : List Bool => decide (word ∈ Q))
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    exact left.evalGate_splice_right right ports Q input ⟨j.val, j.isLt.trans i.isLt⟩
termination_by i.val
decreasing_by all_goals exact Fin.isLt _

/-- The designated output is the second circuit evaluated on the selected produced bits. -/
theorem OracleCircuit.eval_splice {m n : ℕ} (left : OracleCircuit m) (right : OracleCircuit n)
    (ports : Fin n → Fin left.gateCount) (Q : Language) (input : Fin m → Bool) :
    (left.splice right ports).eval Q input = right.eval Q (fun j => left.evalGate Q input
      (ports j)) :=
  left.evalGate_splice_right right ports Q input right.output

end RelativizedClasses

