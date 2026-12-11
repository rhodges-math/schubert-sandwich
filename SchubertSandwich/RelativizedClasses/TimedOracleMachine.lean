import Complexitylib.Models.TuringMachine
import Complexitylib.Models.TuringMachine.OutputSemantics

/-! # Timed deterministic oracle machines

An oracle machine has a separate binary query tape and a work tape initialized with the
advice string. It performs one ordinary transition per step away from its query state.
At the query state it changes state according to membership of the exact word on the
query tape. The tape contents and heads are preserved in this transition.
-/

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- A deterministic machine with a separate initialized advice tape and oracle instructions. -/
structure TimedOracleMachine (k : ℕ) where
  /-- The underlying ordinary machine. -/
  machine : TM (k + 2)
  /-- The work tape initialized with the advice string. -/
  adviceTape : Fin (k + 2)
  /-- An oracle instruction selects the exact query tape and both continuations. -/
  queryAt : machine.Q → Option (Fin (k + 2) × (Bool → machine.Q))
  /-- The work tape used for a query is separate from the advice tape. -/
  queryTape_ne_adviceTape : ∀ state call, queryAt state = some call → call.1 ≠ adviceTape

namespace TimedOracleMachine

variable {k : ℕ}

/-- An initialized work tape contains the advice, and all other tapes are initialized as usual. -/
def initCfg (M : TimedOracleMachine k) (input advice : List Bool) :
    Cfg (k + 2) M.machine.Q :=
  { M.machine.initCfg input with
    work := fun i => Tape.init (if i = M.adviceTape then advice.map Γ.ofBool else []) }

/-- A state change in response to an oracle call, or an ordinary machine transition. -/
noncomputable def step (M : TimedOracleMachine k) (oracle : Language)
    (c : Cfg (k + 2) M.machine.Q) : Option (Cfg (k + 2) M.machine.Q) :=
  if c.state = M.machine.qhalt then none
  else match M.queryAt c.state with
    | some (tape, answer) =>
      some { c with state := answer (decide (∃ query ∈ oracle, (c.work tape).HasOutput query)) }
    | none => M.machine.step c

/-- There is no successor at a halting configuration. -/
theorem step_of_halted (M : TimedOracleMachine k) (oracle : Language)
    {c : Cfg (k + 2) M.machine.Q} (h : M.machine.halted c) : M.step oracle c = none := by
  simp [step, h]

/-- An oracle instruction changes only the control state. -/
theorem step_of_query_instruction (M : TimedOracleMachine k) (oracle : Language)
    {c : Cfg (k + 2) M.machine.Q} {tape : Fin (k + 2)} {answer : Bool → M.machine.Q}
    (hhalt : c.state ≠ M.machine.qhalt) (hquery : M.queryAt c.state = some (tape, answer)) :
    M.step oracle c =
      some { c with state := answer (decide (∃ word ∈ oracle, (c.work tape).HasOutput word)) } := by
  simp only [step, hhalt, ↓reduceIte, hquery]

/-- A query on a tape containing a binary word uses precisely that word. -/
theorem step_of_query (M : TimedOracleMachine k) (oracle : Language)
    {c : Cfg (k + 2) M.machine.Q} {query : List Bool}
    {tape : Fin (k + 2)} {answer : Bool → M.machine.Q}
    (hhalt : c.state ≠ M.machine.qhalt) (hstate : M.queryAt c.state = some (tape, answer))
    (hquery : (c.work tape).HasOutput query) :
    M.step oracle c = some { c with state := answer (decide (query ∈ oracle)) } := by
  have hsem : (∃ word ∈ oracle, (c.work tape).HasOutput word) ↔ query ∈ oracle := by
    constructor
    · rintro ⟨word, hw, hout⟩
      rwa [TM.Tape.HasOutput.eq hout hquery] at hw
    · exact fun hw => ⟨query, hw, hquery⟩
  rw [M.step_of_query_instruction oracle hhalt hstate, hsem]

/-- A state without an oracle instruction takes the ordinary machine transition. -/
theorem step_of_no_query (M : TimedOracleMachine k) (oracle : Language)
    {c : Cfg (k + 2) M.machine.Q} (h : M.queryAt c.state = none) :
    M.step oracle c = M.machine.step c := by
  by_cases hh : c.state = M.machine.qhalt <;> simp [step, TM.step, h, hh]

/-- Reachability in exactly the given number of ordinary and oracle transitions. -/
inductive ReachesIn (M : TimedOracleMachine k) (oracle : Language) :
    ℕ → Cfg (k + 2) M.machine.Q → Cfg (k + 2) M.machine.Q → Prop where
  | zero : ReachesIn M oracle 0 c c
  | succ : M.step oracle c = some c' → ReachesIn M oracle t c' c'' →
      ReachesIn M oracle (t + 1) c c''

/-- Exact run lengths add when two deterministic oracle runs are joined. -/
theorem reachesIn_trans (M : TimedOracleMachine k) (oracle : Language)
    {t s : ℕ} {a b c : Cfg (k + 2) M.machine.Q}
    (hab : M.ReachesIn oracle t a b) (hbc : M.ReachesIn oracle s b c) :
    M.ReachesIn oracle (t + s) a c := by
  induction hab with
  | zero => simpa only [Nat.zero_add] using hbc
  | succ hstep _ ih =>
    simpa only [Nat.add_right_comm] using ReachesIn.succ hstep (ih hbc)

/-- One oracle transition is an exact one-step run. -/
theorem reachesIn_single (M : TimedOracleMachine k) (oracle : Language)
    {a b : Cfg (k + 2) M.machine.Q} (h : M.step oracle a = some b) :
    M.ReachesIn oracle 1 a b :=
  ReachesIn.succ h ReachesIn.zero

/-- Two halting runs from the same configuration have the same length and end state. -/
theorem reachesIn_halted_unique (M : TimedOracleMachine k) (oracle : Language)
    {t s : ℕ} {c a b : Cfg (k + 2) M.machine.Q}
    (ha : M.ReachesIn oracle t c a) (hb : M.ReachesIn oracle s c b)
    (hha : M.machine.halted a) (hhb : M.machine.halted b) : t = s ∧ a = b := by
  induction ha generalizing s b with
  | zero =>
    cases hb with
    | zero => exact ⟨rfl, rfl⟩
    | succ hstep _ => simp [M.step_of_halted oracle hha] at hstep
  | succ hfirst _ ih =>
    cases hb with
    | zero => simp [M.step_of_halted oracle hhb] at hfirst
    | succ hnext hrest =>
      have he := Option.some.inj (hfirst.symm.trans hnext)
      cases he
      obtain ⟨ht, he⟩ := ih hrest hha hhb
      exact ⟨congrArg (· + 1) ht, he⟩

/-- The machine halts after exactly the given time with the specified binary output. -/
def PrintsAt (M : TimedOracleMachine k) (oracle : Language) (input advice output : List Bool)
    (time : ℕ) : Prop :=
  ∃ c, M.ReachesIn oracle time (M.initCfg input advice) c ∧
    M.machine.halted c ∧ c.output.HasOutput output

/-- The machine prints the specified output within the given time bound. -/
def PrintsWithin (M : TimedOracleMachine k) (oracle : Language)
    (input advice output : List Bool) (bound : ℕ) : Prop :=
  ∃ time ≤ bound, M.PrintsAt oracle input advice output time

/-- Exact outputs are unique, regardless of the clock used to certify either output. -/
theorem printsWithin_unique (M : TimedOracleMachine k) (oracle : Language)
    {input advice left right : List Bool} {time₁ time₂ : ℕ}
    (hl : M.PrintsWithin oracle input advice left time₁)
    (hr : M.PrintsWithin oracle input advice right time₂) : left = right := by
  obtain ⟨_, _, c, hl, hh, ho⟩ := hl
  obtain ⟨_, _, d, hr, hh', ho'⟩ := hr
  obtain ⟨_, rfl⟩ := M.reachesIn_halted_unique oracle hl hr hh hh'
  exact TM.Tape.HasOutput.eq ho ho'

end TimedOracleMachine

end RelativizedClasses
