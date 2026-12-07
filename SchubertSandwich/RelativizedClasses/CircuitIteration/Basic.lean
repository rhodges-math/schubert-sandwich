import SchubertSandwich.RelativizedClasses.IndexedParallel
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Find

/-! # A fixed-width deterministic circuit orbit -/

namespace RelativizedClasses.CircuitIteration

open Function

/-- The shortest prefix reaching a test value has no repeated states. -/
theorem firstHit_lt_card {S : Type*} [Fintype S] (next : S → S) (test : S → Bool)
    (start : S) (h : ∃ t, test (next^[t] start) = true) :
    Nat.find h < Fintype.card S := by
  classical
  let first := Nat.find h
  let visit (i : Fin (first + 1)) := next^[i.val] start
  have hprefix (i j : Fin (first + 1)) (hij : i.val < j.val) :
      visit i ≠ visit j := by
    intro he
    have hj : j.val ≤ first := by have := j.isLt; omega
    have hi : first - j.val + i.val < first := by omega
    apply Nat.find_min h hi
    have hv := congrArg (fun s => next^[first - j.val] s) he
    change next^[first - j.val] (next^[i.val] start) =
      next^[first - j.val] (next^[j.val] start) at hv
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply,
      Nat.sub_add_cancel hj] at hv
    rw [hv]
    exact Nat.find_spec h
  have hinj : Function.Injective visit := by
    intro i j he
    rcases lt_trichotomy i.val j.val with hlt | hEq | hgt
    · exact (hprefix i j hlt he).elim
    · exact Fin.ext hEq
    · exact (hprefix j i hgt he.symm).elim
  have hcard := Fintype.card_le_of_injective visit hinj
  rw [Fintype.card_fin] at hcard
  exact hcard

/-- An arbitrary hit of a finite deterministic orbit occurs in its first card-many states. -/
theorem existsHit_iff_lt_card {S : Type*} [Fintype S] (next : S → S) (test : S → Bool)
    (start : S) :
    (∃ t, test (next^[t] start) = true) ↔
      ∃ t < Fintype.card S, test (next^[t] start) = true :=
  ⟨fun h => ⟨Nat.find h, firstHit_lt_card next test start h, Nat.find_spec h⟩,
    fun ⟨t, _, ht⟩ => ⟨t, ht⟩⟩

/-- A simultaneous Boolean successor, a starting row, and a designated accepting bit. -/
structure OrbitInstance where
  /-- One simultaneous update of every state bit. -/
  circuit : ParallelBitCircuit
  /-- The successor produces one bit for each state bit. -/
  count_eq : circuit.literalCount = circuit.resultCount
  /-- The initial state bits. -/
  start : Fin circuit.literalCount → Bool
  /-- The bit read by the accepting test. -/
  accept : Fin circuit.literalCount

/-- Apply all circuit outputs simultaneously. -/
def OrbitInstance.next (ins : OrbitInstance) (s : Fin ins.circuit.literalCount → Bool) :
    Fin ins.circuit.literalCount → Bool :=
  fun i => ins.circuit.eval s (Fin.cast ins.count_eq i)

/-- The Boolean flag for deciding whether the current state accepts. -/
def OrbitInstance.test (ins : OrbitInstance) (s : Fin ins.circuit.literalCount → Bool) : Bool :=
  s ins.accept

/-- The orbit language accepts a well-typed instance whose orbit visits an accepting state. -/
def OrbitInstance.Accepts (ins : OrbitInstance) : Prop :=
  ∃ t, ins.test (ins.next^[t] ins.start) = true

/-- Exactly the initial $2^w$ states suffice, including when the start itself accepts. -/
theorem OrbitInstance.accepts_iff_bounded (ins : OrbitInstance) :
    ins.Accepts ↔ ∃ t < 2 ^ ins.circuit.literalCount, ins.test (ins.next^[t] ins.start) = true := by
  have h := existsHit_iff_lt_card ins.next ins.test ins.start
  rwa [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] at h

/-- Visit the given number of states, testing before calling the successor. -/
def scanOrbit {S : Type*} (next : S → S) (test : S → Bool) : ℕ → S → Bool
  | 0, _ => false
  | n + 1, state => test state || scanOrbit next test n (next state)

/-- The scan tests exactly the required bounded prefix. -/
theorem scanOrbit_eq_true {S : Type*} (next : S → S) (test : S → Bool) (steps : ℕ)
    (start : S) :
    scanOrbit next test steps start = true ↔ ∃ j < steps, test (next^[j] start) = true := by
  induction steps generalizing start with
  | zero => simp [scanOrbit]
  | succ n ih =>
    rw [scanOrbit, Bool.or_eq_true, ih]
    constructor
    · intro h
      rcases h with h | ⟨j, hj, h⟩
      · exact ⟨0, Nat.zero_lt_succ n, h⟩
      · exact ⟨j + 1, by omega, (Function.iterate_succ_apply next j start).symm ▸ h⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inl h
      | succ j =>
        rw [Function.iterate_succ_apply] at h
        exact Or.inr ⟨j, by omega, h⟩

/-- An iteration uses one state, one fixed-width binary timer, and the accumulated answer bit. -/
structure OrbitRegisters (width : ℕ) where
  /-- The current state of the circuit. -/
  state : Fin width → Bool
  /-- The remaining number of states to visit, including the current state. -/
  remaining : Fin (2 ^ (width + 1))
  /-- A visit to an accepting state has already occurred. -/
  hit : Bool

/-- The timer begins at the number of possible states. -/
def OrbitRegisters.init {width : ℕ} (start : Fin width → Bool) :
    OrbitRegisters width :=
  ⟨start, ⟨2 ^ width, by
    have hp : 0 < 2 ^ width := Nat.pow_pos (by decide)
    rw [pow_succ]
    omega⟩, false⟩

/-- A round tests the current state, advances its state bits, and pays one timer tick. -/
def OrbitRegisters.advance {width : ℕ} (next : (Fin width → Bool) → Fin width → Bool)
    (test : (Fin width → Bool) → Bool) (reg : OrbitRegisters width) :
    OrbitRegisters width :=
  if reg.remaining.val = 0 then reg
  else ⟨next reg.state, ⟨reg.remaining.val - 1, (Nat.sub_le _ _).trans_lt reg.remaining.isLt⟩,
    reg.hit || test reg.state⟩

/-- Every round keeps the timer inside its fixed width; a zero timer leaves the state intact. -/
theorem OrbitRegisters.scan_after {width : ℕ} (next : (Fin width → Bool) → Fin width → Bool)
    (test : (Fin width → Bool) → Bool) (reg : OrbitRegisters width) :
    ∀ rounds ≤ reg.remaining.val,
      let result := (advance next test)^[rounds] reg
      result.remaining.val = reg.remaining.val - rounds ∧
      result.state = next^[rounds] reg.state ∧
      result.hit = (reg.hit || scanOrbit next test rounds reg.state) := by
  intro rounds
  induction rounds generalizing reg with
  | zero =>
    intro _
    simp [scanOrbit]
  | succ rounds ih =>
    intro h
    have hpos : reg.remaining.val ≠ 0 := by omega
    let stepped := advance next test reg
    have hrem : stepped.remaining.val = reg.remaining.val - 1 := by
      simp only [stepped, advance, ite_eq_right hpos]
    have hstate : stepped.state = next reg.state := by
      simp only [stepped, advance, ite_eq_right hpos]
    have hhit : stepped.hit = (reg.hit || test reg.state) := by
      simp only [stepped, advance, ite_eq_right hpos]
    have hround : rounds ≤ stepped.remaining.val := by omega
    obtain ⟨h₁, h₂, h₃⟩ := ih stepped hround
    simp only [Function.iterate_succ_apply]
    change ((advance next test)^[rounds] stepped).remaining.val =
      reg.remaining.val - (rounds + 1) ∧
      ((advance next test)^[rounds] stepped).state = next^[rounds] (next reg.state) ∧
      ((advance next test)^[rounds] stepped).hit =
        (reg.hit || scanOrbit next test (rounds + 1) reg.state)
    refine ⟨by rw [h₁, hrem]; omega, h₂.trans (congrArg _ hstate), ?_⟩
    rw [h₃, hhit, hstate, scanOrbit, Bool.or_assoc]

end RelativizedClasses.CircuitIteration
