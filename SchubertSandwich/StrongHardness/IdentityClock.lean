import SchubertSandwich.StrongHardness.IdentityClockCounter

/-! # The linear clock is time constructible

The printer consumes one unary symbol and increments a binary counter
on the output tape. Carrying and returning to the first bit cost twice
the number of cleared ones plus a fixed constant. Summing against the
population of the counter bounds the total run time by a linear function.
-/

namespace StrongHardness

open Complexity

private inductive CounterState where
  | scan | carry | returnHead | halt
  deriving DecidableEq

private instance : Fintype CounterState where
  elems := {.scan, .carry, .returnHead, .halt}
  complete := fun state => by cases state <;> simp

private def keepSymbol : Γ → Γw
  | .zero => .zero
  | .one => .one
  | _ => .blank

private theorem keep_counterTape (bits : List Bool) (head : ℕ) :
    (counterTape bits head).write (keepSymbol (counterTape bits head).read).toΓ =
      counterTape bits head := by
  by_cases hh : head = 0
  · change (if head = 0 then _ else _) = _
    rw [ite_eq_left hh]
  · have hmarker : (counterTape bits head).read ≠ Γ.start :=
      Tape.init_ofBool_cells_ne_start bits head (by omega)
    have hkeep (s : Γ) (hs : s ≠ Γ.start) : (keepSymbol s).toΓ = s := by
      cases s <;> simp_all [keepSymbol]
    rw [hkeep _ hmarker]
    apply Tape.ext
    · exact Tape.write_head _ _
    · unfold Tape.write
      rw [ite_eq_right (show (counterTape bits head).head ≠ 0 from hh)]
      exact Function.update_eq_self _ _

private def counterDelta (state : CounterState) (input output : Γ) :
    CounterState × (Fin 0 → Γw) × Γw × Dir3 × (Fin 0 → Dir3) × Dir3 :=
  let transition : CounterState × Γw × Dir3 := match state with
    | .scan =>
        (if input = Γ.start then .scan else if input = Γ.one then .carry else .halt,
          keepSymbol output, .stay)
    | .carry => if output = Γ.one then (.carry, .zero, .right) else (.returnHead, .one, .left)
    | .returnHead =>
        (if output = Γ.start then .scan else .returnHead, keepSymbol output, .left)
    | .halt => (.halt, keepSymbol output, .stay)
  let (next, write, move) := transition
  let inputMove := if input = Γ.start ∨ state = CounterState.scan ∧ input = Γ.one
    then Dir3.right else Dir3.stay
  (next, Fin.elim0, write, inputMove, Fin.elim0, if output = Γ.start then Dir3.right else move)

private def counterMachine : TM 0 where
  Q := CounterState
  qstart := .scan
  qhalt := .halt
  δ := fun state input _ output => counterDelta state input output
  δ_right_of_start := by
    intro state input work output
    cases state <;> simp [counterDelta]
    all_goals tauto

private def counterConfig (state : CounterState) (input output : Tape) :
    Cfg 0 CounterState :=
  ⟨state, input, Fin.elim0, output⟩

private theorem counterStep {state next : CounterState} (input output target : Tape)
    (iDir oDir : Dir3) (write : Γw) (hs : state ≠ .halt)
    (hdelta : counterDelta state input.read output.read =
      (next, Fin.elim0, write, iDir, Fin.elim0, oDir))
    (houtput : output.writeAndMove write.toΓ oDir = target) :
    counterMachine.step (counterConfig state input output) =
      some (counterConfig next (input.move iDir) target) := by
  unfold TM.step
  change (if state = CounterState.halt then none else _) = _
  rw [ite_eq_right hs]
  change (let (q, writes, written, dir, dirs, moved) :=
      counterDelta state input.read output.read
    some (⟨q, input.move dir, fun i => (Fin.elim0 i : Tape).writeAndMove
      (writes i).toΓ (dirs i), output.writeAndMove written.toΓ moved⟩ :
        Cfg 0 CounterState)) = _
  rw [hdelta]
  apply congrArg some
  exact Cfg.ext rfl rfl (funext fun i => Fin.elim0 i) houtput

private theorem counterRead_ne_start (bits : List Bool) (head : ℕ) (h : 1 ≤ head) :
    (counterTape bits head).read ≠ Γ.start :=
  Tape.init_ofBool_cells_ne_start bits head h

private theorem counterReturn (input : Tape) (hi : input.read ≠ Γ.start)
    (bits : List Bool) (head : ℕ) :
    counterMachine.reachesIn (head + 1) (counterConfig .returnHead input (counterTape bits head))
      (counterConfig .scan input (counterTape bits 1)) := by
  induction head with
  | zero =>
    apply TM.reachesIn.step _ .zero
    apply counterStep input (counterTape bits 0) (counterTape bits 1) .stay .right .blank
      (by decide)
    · change counterDelta .returnHead input.read Γ.start = _
      simp [counterDelta, keepSymbol, hi]
    · rfl
  | succ head ih =>
    apply TM.reachesIn.step _ ih
    have hread : (counterTape bits (head + 1)).read ≠ Γ.start :=
      counterRead_ne_start bits (head + 1) (by omega)
    apply counterStep input (counterTape bits (head + 1)) (counterTape bits head)
      .stay .left (keepSymbol (counterTape bits (head + 1)).read) (by decide)
    · simp [counterDelta, hi, hread]
    · change ((counterTape bits (head + 1)).write _).move .left = _
      rw [keep_counterTape]
      rfl

private theorem counterFinishCarry (input : Tape) (hi : input.read ≠ Γ.start)
    (prior rest : List Bool)
    (hread : (counterTape (prior ++ rest) (prior.length + 1)).read ≠ Γ.one)
    (hresult : counterIncrement rest = true :: rest.tail) :
    counterMachine.reachesIn (prior.length + 2)
      (counterConfig .carry input (counterTape (prior ++ rest) (prior.length + 1)))
      (counterConfig .scan input (counterTape (prior ++ counterIncrement rest) 1)) := by
  rw [hresult]
  apply TM.reachesIn.step _ (counterReturn input hi (prior ++ true :: rest.tail) prior.length)
  apply counterStep input _ _ .stay .left .one (by decide)
  · have hmarker : (counterTape (prior ++ rest) (prior.length + 1)).read ≠ Γ.start :=
      counterRead_ne_start (prior ++ rest) (prior.length + 1) (by omega)
    simp [counterDelta, hi, hread, hmarker]
  · change ((counterTape (prior ++ rest) (prior.length + 1)).write (Γ.ofBool true)).move .left = _
    rw [counterTape_write_prefix]
    rfl

private theorem counterRunCarry (input : Tape) (hi : input.read ≠ Γ.start)
    (prior rest : List Bool) :
    counterMachine.reachesIn (2 * counterCarry rest + prior.length + 2)
      (counterConfig .carry input (counterTape (prior ++ rest) (prior.length + 1)))
      (counterConfig .scan input (counterTape (prior ++ counterIncrement rest) 1)) := by
  induction rest generalizing prior with
  | nil =>
    simp only [counterCarry, Nat.mul_zero, Nat.zero_add]
    exact counterFinishCarry input hi prior [] (by rw [counterTape_read_prefix]; decide) rfl
  | cons first rest ih =>
    cases first
    · simp only [counterCarry, Nat.mul_zero, Nat.zero_add]
      exact counterFinishCarry input hi prior (false :: rest)
        (by simp [counterTape_read_prefix, List.head?, Γ.ofBool]) rfl
    · have ht := ih (prior ++ [false])
      have htime : 2 * counterCarry (true :: rest) + prior.length + 2 =
          (2 * counterCarry rest + (prior ++ [false]).length + 2) + 1 := by
        simp only [counterCarry, List.length_append, List.length_singleton]
        omega
      rw [htime]
      simp only [List.append_assoc, List.singleton_append] at ht
      apply TM.reachesIn.step _ ht
      apply counterStep input _ _ .stay .right .zero (by decide)
      · rw [counterTape_read_prefix]
        simp [counterDelta, hi, List.head?, Γ.ofBool]
      · change ((counterTape (prior ++ true :: rest) (prior.length + 1)).write
          (Γ.ofBool false)).move .right = _
        rw [counterTape_write_prefix]
        simp only [List.length_append, List.length_singleton]
        rfl

private theorem counterConsume (length index : ℕ) (hi : index < length) :
    counterMachine.reachesIn (2 * counterCarry index.bits + 3)
      (counterConfig .scan (counterTape (List.replicate length true) (index + 1))
        (counterTape index.bits 1))
      (counterConfig .scan (counterTape (List.replicate length true) (index + 2))
        (counterTape (index + 1).bits 1)) := by
  let bits := List.replicate length true
  have ht : (counterTape bits (index + 1)).read = Γ.one := by
    change (Tape.init (bits.map Γ.ofBool)).cells (index + 1) = _
    rw [Tape.init_ofBool_cells_lt bits index (by simpa only [bits, List.length_replicate])]
    simp [bits, Γ.ofBool]
  have hnext : (counterTape bits (index + 2)).read ≠ Γ.start :=
    counterRead_ne_start bits (index + 2) (by omega)
  have houtput : (counterTape index.bits 1).read ≠ Γ.start :=
    counterRead_ne_start index.bits 1 le_rfl
  have hcarry := counterRunCarry (counterTape bits (index + 2)) hnext [] index.bits
  simp only [List.length_nil, Nat.add_zero, List.nil_append, counterIncrement_bits] at hcarry
  apply TM.reachesIn.step _ hcarry
  apply counterStep (counterTape bits (index + 1)) (counterTape index.bits 1)
    (counterTape index.bits 1) .right .stay (keepSymbol (counterTape index.bits 1).read)
    (by decide)
  · simp [counterDelta, ht, houtput]
  · exact keep_counterTape _ _

private theorem counterScan (length index : ℕ) (hi : index ≤ length) :
    ∃ steps, steps + 2 * index.bits.count true = 5 * index + 1 ∧
      counterMachine.reachesIn steps (counterMachine.initCfg (List.replicate length true))
        (counterConfig .scan (counterTape (List.replicate length true) (index + 1))
          (counterTape index.bits 1)) := by
  induction index with
  | zero =>
    refine ⟨1, by simp, TM.reachesIn.step ?_ .zero⟩
    have hinit : counterMachine.initCfg (List.replicate length true) =
        counterConfig .scan (counterTape (List.replicate length true) 0) (counterTape [] 0) :=
      Cfg.ext rfl rfl (funext fun i => Fin.elim0 i) rfl
    rw [hinit]
    simp only [Nat.zero_add, Nat.zero_bits]
    apply counterStep _ _ _ .right .right .blank (by decide)
    · rfl
    · rfl
  | succ index ih =>
    obtain ⟨steps, hsteps, hrun⟩ := ih (by omega)
    refine ⟨steps + (2 * counterCarry index.bits + 3), ?_,
      counterMachine.reachesIn_trans hrun (counterConsume length index (by omega))⟩
    have hcount := counterCarry_add_count index.bits
    rw [counterIncrement_bits] at hcount
    omega

/-- The unary input length can be printed in binary in linear time. -/
theorem timeConstructible_id : TimeConstructible id := by
  refine ⟨0, counterMachine, 5, by decide, fun n => ?_⟩
  obtain ⟨steps, hsteps, hrun⟩ := counterScan n n le_rfl
  let input := counterTape (List.replicate n true) (n + 1)
  let output := counterTape n.bits 1
  have hi : input.read = Γ.blank := by
    apply Tape.init_ofBool_cells_ge
    rw [List.length_replicate]
  have ho : output.read ≠ Γ.start :=
    counterRead_ne_start n.bits 1 le_rfl
  let done := counterConfig .halt input output
  have hlast : counterMachine.reachesIn 1 (counterConfig .scan input output) done := by
    apply TM.reachesIn.step _ .zero
    apply counterStep input output output .stay .stay (keepSymbol output.read) (by decide)
    · simp [counterDelta, hi, ho]
    · exact keep_counterTape _ _
  refine ⟨steps + 1, by change steps + 1 ≤ 5 * (n + 1); omega, done,
    counterMachine.reachesIn_trans hrun hlast, rfl, ?_⟩
  constructor
  · intro i h
    exact Tape.init_ofBool_cells_lt _ _ h
  · exact Tape.init_ofBool_cells_ge _ _ le_rfl

end StrongHardness
