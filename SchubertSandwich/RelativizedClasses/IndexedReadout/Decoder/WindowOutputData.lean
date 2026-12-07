import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.WindowOutputPorts
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.DelimiterFlags

/-! # Extract data and delimiter tags from a completed tape row -/

namespace RelativizedClasses

open Complexity CircuitIteration

/-- Each payload or delimiter port selects one of the two bits of an output symbol. -/
def windowOutputDatumPort (k states width time : ℕ) (hw : time + 1 < width)
    (i : Fin (oraclePrefixWidth time)) : WindowPort k states width :=
  let tape : Fin (k + 2) := ⟨k + 1, by omega⟩
  if h : i.val < time then
    .inr (.inr ((tape, ⟨i.val + 1, by omega⟩), 2))
  else
    .inr (.inr ((tape, ⟨i.val - time + 1, by
      have hi := i.isLt
      unfold oraclePrefixWidth at hi
      omega⟩), 1))

/-- Read the raw value and delimiter bits before computing the unique length flag. -/
noncomputable def windowOutputDatumPorts {k : ℕ} (M : TM k) (width arity time : ℕ)
    (hw : time + 1 < width) (fixed : List Bool) : OraclePorts arity (oraclePrefixWidth time) :=
  let ports := windowOutputOraclePorts M width arity time fixed
  ⟨ports.circuit, ports.output ∘ windowPortEquiv k (Fintype.card M.Q) width ∘
    windowOutputDatumPort k (Fintype.card M.Q) width time hw⟩

/-- Reading those ports gives the corresponding symbols on the completed Turing row. -/
theorem windowOutputDatumPorts_value {k : ℕ} (M : TM k) (width arity time : ℕ)
    (hw : time + 1 < width) (fixed : List Bool) (Q : Language) (input : Fin arity → Bool)
    {cfg : Cfg k M.Q}
    (row : (windowOrbitInstance M width (fixed ++ List.ofFn input)).next^[time]
      (windowOrbitInstance M width (fixed ++ List.ofFn input)).start = windowStateWires M
        cfg width) :
    (windowOutputDatumPorts M width arity time hw fixed).value Q input =
      fun i => windowPortValue M cfg width
        (windowOutputDatumPort k (Fintype.card M.Q) width time hw i) := by
  funext i
  let port := windowOutputDatumPort k (Fintype.card M.Q) width time hw i
  change (windowOutputOraclePorts M width arity time fixed).value Q input
    ((windowPortEquiv k (Fintype.card M.Q) width) port) = _
  rw [windowOutputOraclePorts_value, row]
  simp only [windowStateWires, Equiv.symm_apply_apply, port]

private theorem windowOutputPort_symbol {k width : ℕ} (M : TM k) (c : Cfg k M.Q)
    (pos : Fin width) (bit : Fin 2) :
    windowPortValue M c width (.inr (.inr ((⟨k + 1, by omega⟩, pos), bit.succ))) =
      tapeSymbolBit (c.output.cells pos.val) bit := by
  have hne : ¬k + 1 < k := by omega
  have hneq : k + 1 ≠ k := by omega
  have hbit : bit.succ.val ≠ 0 := by simp
  simp only [windowPortValue, finiteTapeOf, hbit, hne, hneq, ite_false]
  rfl

/-- The payload ports agree with every bit before the first output delimiter. -/
theorem windowOutputDatum_payload {k width time : ℕ} (M : TM k) (cfg : Cfg k M.Q)
    (hw : time + 1 < width) {word : List Bool} (hword : word.length ≤ time)
    (output : cfg.output.HasOutput word) :
    let data (i : Fin (oraclePrefixWidth time)) := windowPortValue M cfg width
      (windowOutputDatumPort k (Fintype.card M.Q) width time hw i)
    ∀ i (hi : i < word.length),
      data ⟨i, by unfold oraclePrefixWidth; omega⟩ = word[i] := by
  dsimp only
  intro i hi
  have ht : i < time := hi.trans_le hword
  unfold windowOutputDatumPort
  rw [dite_eq_left ht]
  change windowPortValue M cfg width
    (.inr (.inr ((⟨k + 1, by omega⟩, ⟨i + 1, by omega⟩), (1 : Fin 2).succ))) = _
  rw [windowOutputPort_symbol, output.1 i hi]
  cases word[i] <;> rfl

/-- Every cell before the computed delimiter has a zero tag, and that delimiter has a one tag. -/
theorem windowOutputDatum_tags {k width time : ℕ} (M : TM k) (cfg : Cfg k M.Q)
    (hw : time + 1 < width) {word : List Bool} (hword : word.length ≤ time)
    (output : cfg.output.HasOutput word) :
    let data (i : Fin (oraclePrefixWidth time)) := windowPortValue M cfg width
      (windowOutputDatumPort k (Fintype.card M.Q) width time hw i)
    let final : Fin (time + 1) := ⟨word.length, Nat.lt_succ_of_le hword⟩
    oraclePrefixFlag time data final = true ∧
      ∀ j : Fin (time + 1), j.val < final.val → oraclePrefixFlag time data j = false := by
  dsimp only
  have tag (j : Fin (time + 1)) :
      oraclePrefixFlag time (fun i => windowPortValue M cfg width
        (windowOutputDatumPort k (Fintype.card M.Q) width time hw i)) j =
        tapeSymbolBit (cfg.output.cells (j.val + 1)) 0 := by
    unfold oraclePrefixFlag windowOutputDatumPort
    dsimp only
    have htest : ¬time + j.val < time := by omega
    rw [dite_eq_right htest]
    change windowPortValue M cfg width
      (.inr (.inr ((⟨k + 1, by omega⟩, ⟨time + j.val - time + 1, by
        have := j.isLt
        omega⟩), (0 : Fin 2).succ))) = _
    rw [windowOutputPort_symbol]
    change tapeSymbolBit (cfg.output.cells (time + j.val - time + 1)) 0 = _
    rw [Nat.add_sub_cancel_left]
  refine ⟨?_, ?_⟩
  · rw [tag, output.2]
    rfl
  · intro j hj
    rw [tag, output.1 j.val hj]
    cases word[j.val] <;> rfl

end RelativizedClasses

