import Complexitylib.Models.TuringMachine.OutputSemantics
import Complexitylib.Models.TuringMachine.Combinators.Internal.SentinelStep
import Complexitylib.Mathlib.NatBits

/-! # Deterministic machines with a natural-number membership oracle -/

namespace RelativizedClasses

open Complexity

/-- A deterministic machine with designated query states and a work tape for the query.
The two oracle replies select continuation states without changing any tape. -/
structure NatOracleMachine (n : ℕ) where
  /-- The ordinary finite-state transitions. -/
  program : TM n
  /-- The work tape containing the binary query. -/
  queryTape : Fin n
  /-- The states in which the next step is an oracle query. -/
  queryState : program.Q → Bool
  /-- The state selected by each possible oracle answer. -/
  afterQuery : program.Q → Bool → program.Q

private noncomputable def tapeWord (tape : Tape) : List Bool := by
  classical
  exact if h : ∃ bits, tape.HasOutput bits then Classical.choose h else []

private theorem tapeWord_eq {tape : Tape} {bits : List Bool} (hbits : tape.HasOutput bits) :
    tapeWord tape = bits := by
  classical
  unfold tapeWord
  rw [dite_eq_left ⟨bits, hbits⟩]
  exact TM.Tape.HasOutput.eq (Classical.choose_spec ⟨bits, hbits⟩) hbits

/-- A query step reads the big-endian query word and takes the corresponding continuation. -/
noncomputable def NatOracleMachine.step {n : ℕ} (M : NatOracleMachine n) (A : Set ℕ)
    (c : Cfg n M.program.Q) : Option (Cfg n M.program.Q) := by
  classical
  exact if c.state = M.program.qhalt then none
    else if M.queryState c.state then
      let answer := decide (Nat.fromBitsLE (tapeWord (c.work M.queryTape)).reverse ∈ A)
      some {c with state := M.afterQuery c.state answer}
    else M.program.step c

/-- Without a query, the transition is exactly the original machine's transition. -/
theorem NatOracleMachine.step_ordinary {n : ℕ} (M : NatOracleMachine n) (A : Set ℕ)
    (c : Cfg n M.program.Q) (ordinary : M.queryState c.state = false) :
    M.step A c = M.program.step c := by
  classical
  unfold NatOracleMachine.step
  by_cases stopped : c.state = M.program.qhalt
  · rw [ite_eq_left stopped, TM.step, ite_eq_left stopped]
  · rw [ite_eq_right stopped, ordinary]
    rfl

/-- A well-formed query receives its membership bit in one step. -/
theorem NatOracleMachine.step_query {n : ℕ} (M : NatOracleMachine n) (A : Set ℕ)
    (c : Cfg n M.program.Q) (alive : c.state ≠ M.program.qhalt)
    (asks : M.queryState c.state = true) (word : List Bool)
    (hword : (c.work M.queryTape).HasOutput word) :
    (by
      classical
      exact M.step A c = some {c with
        state := M.afterQuery c.state (decide (Nat.fromBitsLE word.reverse ∈ A))}) := by
  classical
  unfold NatOracleMachine.step
  rw [ite_eq_right alive, ite_eq_left asks, tapeWord_eq hword]

/-- Reachability for the deterministic computation with a fixed membership oracle. -/
def NatOracleMachine.reaches {n : ℕ} (M : NatOracleMachine n) (A : Set ℕ)
    (c c' : Cfg n M.program.Q) : Prop :=
  Relation.ReflTransGen (fun before after => M.step A before = some after) c c'

/-- The output bit and decision-space bound, counting the query tape as a work tape. -/
def NatOracleMachine.decidesBitWithin {n : ℕ} (M : NatOracleMachine n) (A : Set ℕ)
    (input : List Bool) (value : Bool) (space : ℕ) : Prop :=
  (∀ c, M.reaches A (M.program.initCfg input) c → c.WithinDecisionSpace input.length space) ∧
    ∃ c, M.reaches A (M.program.initCfg input) c ∧ M.program.halted c ∧
      c.output.cells 1 = Γ.ofBool value

/-- Every reached configuration charges the query-tape head as ordinary workspace. -/
theorem NatOracleMachine.queryHead_le {n : ℕ} (M : NatOracleMachine n) {A : Set ℕ}
    {input : List Bool} {value : Bool} {space : ℕ}
    (h : M.decidesBitWithin A input value space) {c : Cfg n M.program.Q}
    (hc : M.reaches A (M.program.initCfg input) c) : (c.work M.queryTape).head ≤ space :=
  (h.1 c hc).1.1 M.queryTape

/-- Read a bounded tape window from the specified cell until the first nondigit. -/
def boundedTapeDigits (cells : ℕ → Γ) : ℕ → ℕ → List Bool
  | 0, _ => []
  | fuel + 1, start => match cells start with
    | .zero => false :: boundedTapeDigits cells fuel (start + 1)
    | .one => true :: boundedTapeDigits cells fuel (start + 1)
    | _ => []

private theorem boundedTapeDigits_eq (cells : ℕ → Γ) (word : List Bool) (fuel start : ℕ)
    (hSize : word.length ≤ fuel)
    (digits : ∀ i (hi : i < word.length), cells (start + i) = Γ.ofBool (word[i]'hi))
    (last : cells (start + word.length) = Γ.blank) : boundedTapeDigits cells fuel start = word := by
  induction word generalizing fuel start with
  | nil =>
      cases fuel
      · rfl
      · simp only [List.length_nil, Nat.add_zero] at last
        simp only [boundedTapeDigits, last]
  | cons bit tail ih =>
      cases fuel with
      | zero => simp at hSize
      | succ fuel =>
        have first := digits 0 (by simp)
        simp only [Nat.add_zero, List.getElem_cons_zero] at first
        have rest (i : ℕ) (hi : i < tail.length) :
            cells (start + 1 + i) = Γ.ofBool tail[i] := by
          simpa only [Nat.add_assoc, Nat.add_comm 1 i, List.getElem_cons_succ] using
            digits (i + 1) (Nat.succ_lt_succ hi)
        have after : cells (start + 1 + tail.length) = Γ.blank := by
          simpa only [Nat.add_assoc, Nat.add_comm 1 tail.length, List.length_cons] using last
        have ht := ih fuel (start + 1) (Nat.le_of_succ_le_succ hSize) rest after
        cases bit <;> simp only [boundedTapeDigits, first, Γ.ofBool, ht]

end RelativizedClasses
