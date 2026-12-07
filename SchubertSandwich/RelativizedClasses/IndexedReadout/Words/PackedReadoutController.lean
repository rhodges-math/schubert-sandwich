import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutDispatch

/-! # Work words at the checkpoints of a bounded-space readout -/

namespace RelativizedClasses

open Complexity

/-- The loop frame starts with zero. A terminal frame starts with one and carries just its answer.
-/
def packedReadoutFrame {width : ℕ} (environment : List Bool) (state : ParallelReadState width) :
    List Bool :=
  if finalReadoutWord state.code then [true, state.code[1]?.getD false]
  else false :: pair environment state.code

/-- A terminal frame has a leading one followed by its answer. -/
theorem packedReadoutFrame_final {width : ℕ} (environment : List Bool) (value : Bool) :
    packedReadoutFrame environment (.ret value [] : ParallelReadState width) = [true, value] := by
  simp [packedReadoutFrame, finalReadoutWord, ParallelReadState.code, parallelStackCode]

/-- Every nonterminal frame has a leading zero followed by its data. -/
theorem packedReadoutFrame_active {width : ℕ} (environment : List Bool)
    (state : ParallelReadState width) (nonterminal : ∀ v, state ≠ .ret v []) :
    packedReadoutFrame environment state = false :: pair environment state.code := by
  have unfinished : finalReadoutWord state.code ≠ true := by
    intro h
    obtain ⟨bit, equal⟩ := (finalReadoutWord_code state).mp h
    exact nonterminal bit equal
  simp [packedReadoutFrame, unfinished]

/-- The controller needs only the two tag bits before it selects a subroutine. -/
def packedReadoutTag (word : List Bool) : List Bool :=
  ((readoutAction (word.drop 1)).code).take 2

/-- The companion payload is passed to the selected routine as its complete compact input. -/
def packedReadoutPayload (word : List Bool) : List Bool :=
  ((readoutAction (word.drop 1)).code).drop 2

/-- Extracting the two-bit dispatch tag takes polynomial time. -/
theorem packedReadoutTag_mem_FP : packedReadoutTag ∈ FP := by
  have action := mem_FP_comp (drop_mem_FP id_mem_FP (UnaryFn.const 1)) readoutActionCode_mem_FP
  exact take_mem_FP action (UnaryFn.const 2)

/-- Extracting the dispatch payload takes polynomial time. -/
theorem packedReadoutPayload_mem_FP : packedReadoutPayload ∈ FP := by
  have action := mem_FP_comp (drop_mem_FP id_mem_FP (UnaryFn.const 1)) readoutActionCode_mem_FP
  exact drop_mem_FP action (UnaryFn.const 2)

/-- Run the bounded arithmetic part of a controller round on the saved state and short reply. -/
def packedReadoutNext (packet : List Bool) : List Bool :=
  let frame := (pairFst packet).drop 1
  let answer := pairSnd packet
  let next := advanceReadoutFrame frame answer
  let state := pairSnd next
  if finalReadoutWord state then [true, state[1]?.getD false] else false :: next

/-- The branch result is compact, including when the sole remaining state becomes a verdict. -/
theorem packedReadoutNext_mem_FP : packedReadoutNext ∈ FP := by
  let frame := drop_mem_FP pairFst_mem_FP (UnaryFn.const 1)
  have next : (fun x => advanceReadoutFrame ((pairFst x).drop 1) (pairSnd x)) ∈ FP :=
    mem_FP_of_eq (mem_FP_comp (mem_FP_pair frame pairSnd_mem_FP) advanceReadoutFrame_mem_FP)
      (fun _ => by simp only [Function.comp_apply, pairFst_pair, pairSnd_pair])
  have state := mem_FP_comp next pairSnd_mem_FP
  have flag := FPPred.getBit state (UnaryFn.const 0)
  have length := FPPred.eq (UnaryFn.length state) (UnaryFn.const 2)
  have terminal := (flag.and length).of_iff
    (q := fun x => finalReadoutWord (pairSnd
      (advanceReadoutFrame ((pairFst x).drop 1) (pairSnd x))) = true) (fun _ => by
      simp [finalReadoutWord, Bool.and_eq_true])
  have value := FPPred.getBit state (UnaryFn.const 1)
  have bit : (fun x => [(pairSnd (advanceReadoutFrame ((pairFst x).drop 1) (pairSnd x)))[1]?.getD
      false]) ∈ FP := by
    refine mem_FP_of_eq value.flag_mem_FP fun packet => ?_
    simp only [Function.comp_apply]
    simp only [Bool.decide_eq_true]
  exact terminal.ite_mem_FP (mem_FP_comp bit (Cobham.cons_mem_FP true))
    (mem_FP_comp next (Cobham.cons_mem_FP false))

/-- Applying a typed reply to a packed frame implements the typed next state. -/
theorem packedReadoutNext_code {circuit : ParallelBitCircuit}
    (environment : List Bool) (literals : Fin circuit.literalCount → Bool)
    {old next : ParallelReadState circuit.width}
    (active : ∀ v, old ≠ .ret v []) (step : circuit.readStep literals old = some next) :
    packedReadoutNext
      (pair (packedReadoutFrame environment old) (circuit.readoutAnswer literals old)) =
      packedReadoutFrame environment next := by
  rw [packedReadoutFrame_active environment old active]
  unfold packedReadoutNext
  simp only [pairFst_pair, pairSnd_pair, List.drop_succ_cons, List.drop_zero]
  rw [advanceReadoutFrame_code environment literals step]
  simp [packedReadoutFrame]

end RelativizedClasses
