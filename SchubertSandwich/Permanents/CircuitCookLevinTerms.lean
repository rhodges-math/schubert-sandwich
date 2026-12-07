import SchubertSandwich.Permanents.CircuitCookLevinUpdate
import SchubertSandwich.Permanents.CircuitCookLevinReadIndex

/-! # Local Boolean formulas for a tape step

Each transition term tests the seven signals of a read tuple and one extra
condition for the output. The extra condition is a constant for a written
symbol, a state or a head, and is the old cell signal otherwise.
-/

namespace Permanents

open Complexity Complexity.SAT

/-- An input of a local formula is either a constant or a preceding configuration signal. -/
abbrev CircuitAtom (Q : Type) := Bool ⊕ CircuitSignal Q

/-- Evaluate a constant or one configuration signal. -/
def CircuitAtom.eval {Q : Type} [DecidableEq Q] (cfg : Cfg 1 Q) :
    CircuitAtom Q → Bool
  | .inl constant => constant
  | .inr signal => signal.eval cfg

private def CircuitRead.term {width : ℕ} (machine : NTM 1)
    (r : CircuitRead machine.Q width) (choice : Bool) (signal : CircuitSignal machine.Q) :
    List (CircuitAtom machine.Q) :=
  r.signals.map Sum.inr ++ [
    match r.fixedSignal machine choice signal with
    | some value => Sum.inl value
    | none => Sum.inr signal]

/-- A disjunction of bounded-width terms giving one signal in the next configuration. -/
noncomputable def circuitTransitionTerms (machine : NTM 1) (width : ℕ) (choice : Bool)
    (signal : CircuitSignal machine.Q) : List (List (CircuitAtom machine.Q)) :=
  (circuitReads machine width).map fun r => r.term machine choice signal

/-- The eight atom positions in a read tuple's conjunction. -/
def CircuitRead.atom {width : ℕ} (machine : NTM 1)
    (r : CircuitRead machine.Q width) (choice : Bool) (signal : CircuitSignal machine.Q)
    (index : Fin 8) : CircuitAtom machine.Q :=
  ![.inr (.state r.state), .inr (.head 0 (r.position 0)),
    .inr (.cell 0 (r.position 0) (r.symbol 0)),
    .inr (.head 1 (r.position 1)), .inr (.cell 1 (r.position 1) (r.symbol 1)),
    .inr (.head 2 (r.position 2)), .inr (.cell 2 (r.position 2) (r.symbol 2)),
    match r.fixedSignal machine choice signal with
    | some value => .inl value
    | none => .inr signal] index

private theorem CircuitRead.term_get {width : ℕ} (machine : NTM 1)
    (r : CircuitRead machine.Q width) (choice : Bool) (signal : CircuitSignal machine.Q)
    (index : Fin 8) :
    (r.term machine choice signal)[index.val]? = some (r.atom machine choice signal index) := by
  fin_cases index <;> rfl

/-- A transition term's row and column select a single packed atom. -/
theorem circuitTransitionTerms_get (machine : NTM 1) (width : ℕ) (choice : Bool)
    (signal : CircuitSignal machine.Q)
    (row : Fin (circuitTransitionTerms machine width choice signal).length) (col : Fin 8) :
    (circuitTransitionTerms machine width choice signal)[row.val][col.val]? =
      some ((circuitReadOfIndex machine width
        ⟨row.val, by simpa only [circuitTransitionTerms, List.length_map, circuitReads_length]
          using row.isLt⟩).atom machine choice signal col) := by
  simp only [circuitTransitionTerms, List.getElem_map, circuitReads, List.getElem_ofFn]
  exact CircuitRead.term_get _ _ _ _ _

private theorem CircuitRead.term_eval {width : ℕ} (machine : NTM 1)
    (r : CircuitRead machine.Q width) (choice : Bool) (signal : CircuitSignal machine.Q)
    (cfg : Cfg 1 machine.Q) :
    (r.term machine choice signal).all (CircuitAtom.eval cfg) =
      (r.signals.all (CircuitSignal.eval cfg) &&
        (r.fixedSignal machine choice signal).getD (signal.eval cfg)) := by
  unfold CircuitRead.term
  simp only [List.all_append, List.all_map, List.all_cons, List.all_nil, Bool.and_true,
    CircuitAtom.eval]
  cases r.fixedSignal machine choice signal <;> rfl

/-- Evaluation of the disjunction gives the specified signal of the next configuration. -/
theorem circuitTransitionTerms_eval {width : ℕ} (machine : NTM 1)
    (cfg : Cfg 1 machine.Q) (within : ∀ tape, (circuitTape cfg tape).head < width)
    (choice : Bool) (signal : CircuitSignal machine.Q) :
    (circuitTransitionTerms machine width choice signal).any
        (fun term => term.all (CircuitAtom.eval cfg)) =
      signal.eval (traceStep machine cfg choice) := by
  apply Bool.eq_iff_iff.mpr
  simp only [circuitTransitionTerms, List.any_eq_true, List.mem_map]
  constructor
  · rintro ⟨_, ⟨r, _, rfl⟩, h⟩
    rw [CircuitRead.term_eval, Bool.and_eq_true, CircuitRead.signals_eval_iff cfg within] at h
    obtain ⟨rfl, h⟩ := h
    rwa [CircuitRead.fixedSignal_ofCfg] at h
  · intro h
    let r := CircuitRead.ofCfg cfg within
    refine ⟨r.term machine choice signal, ⟨r, mem_circuitReads machine width r, rfl⟩, ?_⟩
    rw [CircuitRead.term_eval, Bool.and_eq_true, CircuitRead.signals_eval_iff cfg within]
    exact ⟨rfl, (CircuitRead.fixedSignal_ofCfg machine cfg within choice signal).trans h⟩

/-- Each term consists of seven read checks and one condition on the output signal. -/
theorem circuitTransitionTerms_term_length (machine : NTM 1) (width : ℕ) (choice : Bool)
    (signal : CircuitSignal machine.Q) {term : List (CircuitAtom machine.Q)}
    (h : term ∈ circuitTransitionTerms machine width choice signal) : term.length = 8 := by
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp h
  simp [CircuitRead.term, CircuitRead.signals]

/-- A transition has exactly one term for each read tuple. -/
theorem circuitTransitionTerms_length (machine : NTM 1) (width : ℕ) (choice : Bool)
    (signal : CircuitSignal machine.Q) :
    (circuitTransitionTerms machine width choice signal).length =
      circuitReadCount machine width := by
  rw [circuitTransitionTerms, List.length_map, circuitReads_length]

/-- The signal uses a position inside the specified tape window. -/
def CircuitSignal.inWindow {Q : Type} (width : ℕ) : CircuitSignal Q → Prop
  | .state _ => True
  | .head _ position | .cell _ position _ => position < width

/-- Constant inputs are allowed and tape signals must belong to the given window. -/
def CircuitAtom.inWindow {Q : Type} (width : ℕ) : CircuitAtom Q → Prop
  | .inl _ => True
  | .inr signal => signal.inWindow width

/-- A formula for one bounded signal uses only bounded signals of the preceding layer. -/
theorem circuitTransitionTerms_inWindow (machine : NTM 1) (width : ℕ) (choice : Bool)
    {signal : CircuitSignal machine.Q} (hsignal : signal.inWindow width) :
    ∀ term ∈ circuitTransitionTerms machine width choice signal, ∀ atom ∈ term,
      CircuitAtom.inWindow width atom := by
  intro term ht atom ha
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp ht
  simp only [CircuitRead.term, List.mem_append, List.mem_map, List.mem_singleton] at ha
  rcases ha with ⟨s, hs, rfl⟩ | ha
  · simp only [CircuitAtom.inWindow, CircuitRead.signals, List.mem_cons,
      List.not_mem_nil, or_false] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · trivial
    all_goals exact (r.position _).isLt
  · cases hfixed : r.fixedSignal machine choice signal <;> rw [hfixed] at ha
    · subst atom
      exact hsignal
    · subst atom
      trivial

end Permanents
