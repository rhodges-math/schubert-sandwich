import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.BinaryAddressArithmetic
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadStateEncoding
import Complexitylib.Classes.P.StringAccess

/-! # One step on the compact indexed-evaluation word -/

namespace RelativizedClasses

open Complexity

private def makeReadWord (layer address stack : List Bool) : List Bool :=
  false :: pair layer (pair address stack)

private def makeReturnWord (value : Bool) (stack : List Bool) : List Bool :=
  true :: value :: stack

private def expandGateWord (layer stack instruction : List Bool) : List Bool :=
  let first := instruction[0]?.getD false
  let second := instruction[1]?.getD false
  let third := instruction[2]?.getD false
  let operands := instruction.drop 3
  if first then
    let frame := [false, true, third] ++ pair layer (pairSnd operands)
    makeReadWord layer (pairFst operands) (pair frame stack)
  else if second then
    makeReadWord layer operands (if third then pair [false, false, false] stack else stack)
  else makeReturnWord third stack

private def continueReturnWord (value : Bool) (stack : List Bool) : List Bool :=
  if stack.isEmpty then makeReturnWord value stack
  else
    let frame := pairFst stack
    let tail := pairSnd stack
    let first := frame[0]?.getD false
    let second := frame[1]?.getD false
    let third := frame[2]?.getD false
    if first then
      makeReturnWord (if second then third || value else third && value) tail
    else if second then
      let pending := frame.drop 3
      makeReadWord (pairFst pending) (pairSnd pending) (pair [true, third, value] tail)
    else makeReturnWord (!value) tail

/-- Use the indexed literal or the instruction description to advance one evaluation step. -/
def indexedReadoutWordStep (state answer : List Bool) : List Bool :=
  if state[0]?.getD false then
    continueReturnWord (state[1]?.getD false) (state.drop 2)
  else
    let request := state.drop 1
    let layer := pairFst request
    let stack := pairSnd (pairSnd request)
    if layer.isEmpty then makeReturnWord (answer[0]?.getD false) stack
    else expandGateWord (binaryAddressPred layer) stack answer

private theorem bitFlag_mem_FP {value : List Bool → Bool}
    (test : FPPred fun data => value data = true) : (fun data => [value data]) ∈ FP := by
  refine mem_FP_of_eq test.flag_mem_FP fun data => ?_
  cases value data <;> simp

private theorem makeReadWord_mem_FP {layer address stack : List Bool → List Bool}
    (hl : layer ∈ FP) (ha : address ∈ FP) (hs : stack ∈ FP) :
    (fun data => makeReadWord (layer data) (address data) (stack data)) ∈ FP :=
  mem_FP_comp (mem_FP_pair hl (mem_FP_pair ha hs)) (Cobham.cons_mem_FP false)

private theorem makeReturnWord_mem_FP {value : List Bool → Bool} {stack : List Bool → List Bool}
    (hv : FPPred fun data => value data = true) (hs : stack ∈ FP) :
    (fun data => makeReturnWord (value data) (stack data)) ∈ FP :=
  mem_FP_comp (Cobham.appendFn_mem_FP (bitFlag_mem_FP hv) hs) (Cobham.cons_mem_FP true)

private theorem empty_fpPred {word : List Bool → List Bool} (hw : word ∈ FP) :
    FPPred fun data => (word data).isEmpty = true :=
  (FPPred.eq (UnaryFn.length hw) (UnaryFn.const 0)).of_iff fun _ =>
    List.isEmpty_iff_length_eq_zero.symm

private theorem expandGateWord_mem_FP {layer stack instruction : List Bool → List Bool}
    (hl : layer ∈ FP) (hs : stack ∈ FP) (hi : instruction ∈ FP) :
    (fun data => expandGateWord (layer data) (stack data) (instruction data)) ∈ FP := by
  have first := FPPred.getBit hi (UnaryFn.const 0)
  have second := FPPred.getBit hi (UnaryFn.const 1)
  have third := FPPred.getBit hi (UnaryFn.const 2)
  have operands := drop_mem_FP hi (UnaryFn.const 3)
  have left := mem_FP_comp operands pairFst_mem_FP
  have right := mem_FP_comp operands pairSnd_mem_FP
  have frame := Cobham.appendFn_mem_FP (constFn_mem_FP [false, true]) (bitFlag_mem_FP third)
  have pushTwo := mem_FP_pair (Cobham.appendFn_mem_FP frame (mem_FP_pair hl right)) hs
  have pushOne := third.ite_mem_FP (mem_FP_pair (constFn_mem_FP [false, false, false]) hs) hs
  exact first.ite_mem_FP (makeReadWord_mem_FP hl left pushTwo)
    (second.ite_mem_FP (makeReadWord_mem_FP hl operands pushOne) (makeReturnWord_mem_FP third hs))

private theorem continueReturnWord_mem_FP {value : List Bool → Bool} {stack : List Bool → List Bool}
    (hv : FPPred fun data => value data = true) (hs : stack ∈ FP) :
    (fun data => continueReturnWord (value data) (stack data)) ∈ FP := by
  let frame := pairFst ∘ stack
  let thirdBit := fun data => (frame data)[2]?.getD false
  let secondBit := fun data => (frame data)[1]?.getD false
  have hframe : frame ∈ FP := mem_FP_comp hs pairFst_mem_FP
  have tail := mem_FP_comp hs pairSnd_mem_FP
  have first := FPPred.getBit hframe (UnaryFn.const 0)
  have second : FPPred fun data => secondBit data = true :=
    FPPred.getBit hframe (UnaryFn.const 1)
  have third : FPPred fun data => thirdBit data = true :=
    FPPred.getBit hframe (UnaryFn.const 2)
  have pending := drop_mem_FP hframe (UnaryFn.const 3)
  have combine : FPPred fun data =>
      (if secondBit data then thirdBit data || value data else thirdBit data && value data) =
        true := by
    refine ((second.and (third.or hv)).or (second.not.and (third.and hv))).of_iff fun data => ?_
    cases secondBit data <;> simp [Bool.or_eq_true, Bool.and_eq_true]
  have negate : FPPred (fun data => (!value data) = true) := by
    refine hv.not.of_iff fun data => ?_
    exact Bool.eq_false_iff.symm.trans (Iff.of_eq (Bool.not_eq_true_eq_eq_false _)).symm
  have newFrame := mem_FP_comp
    (Cobham.appendFn_mem_FP (bitFlag_mem_FP third) (bitFlag_mem_FP hv)) (Cobham.cons_mem_FP true)
  have push := mem_FP_pair newFrame tail
  have follow := makeReadWord_mem_FP (mem_FP_comp pending pairFst_mem_FP)
    (mem_FP_comp pending pairSnd_mem_FP) push
  exact (empty_fpPred hs).ite_mem_FP (makeReturnWord_mem_FP hv hs)
    (first.ite_mem_FP (makeReturnWord_mem_FP combine tail)
      (second.ite_mem_FP follow (makeReturnWord_mem_FP negate tail)))

/-- Computing the next state word needs only the current state and the short answer. -/
theorem indexedReadoutWordStep_mem_FP {state answer : List Bool → List Bool}
    (hs : state ∈ FP) (ha : answer ∈ FP) :
    (fun data => indexedReadoutWordStep (state data) (answer data)) ∈ FP := by
  have returning := FPPred.getBit hs (UnaryFn.const 0)
  have value := FPPred.getBit hs (UnaryFn.const 1)
  have stack := drop_mem_FP hs (UnaryFn.const 2)
  have request := drop_mem_FP hs (UnaryFn.const 1)
  have layer := mem_FP_comp request pairFst_mem_FP
  have readStack := mem_FP_comp (mem_FP_comp request pairSnd_mem_FP) pairSnd_mem_FP
  have literal := FPPred.getBit ha (UnaryFn.const 0)
  have descend := mem_FP_comp layer binaryAddressPred_mem_FP
  exact returning.ite_mem_FP (continueReturnWord_mem_FP value stack)
    ((empty_fpPred layer).ite_mem_FP (makeReturnWord_mem_FP literal readStack)
      (expandGateWord_mem_FP descend readStack ha))

/-- The descriptor to a positive layer, or the literal to layer zero. -/
def ParallelBitCircuit.readoutAnswer (circuit : ParallelBitCircuit)
    (literals : Fin circuit.literalCount → Bool) : ParallelReadState circuit.width → List Bool
  | .read 0 wire _ => [circuit.layer literals 0 wire]
  | .read (layer + 1) wire _ =>
    if h : layer < circuit.depth then (circuit.gate ⟨layer, h⟩ wire).code
    else [false, false, false]
  | .ret _ _ => []

private theorem positiveBits_nonempty (n : ℕ) : (n + 1).bits.isEmpty = false := by
  apply Bool.eq_false_of_not_eq_true
  intro empty
  have size0 : (n + 1).size = 0 := by
    rw [← Nat.size_eq_bits_len]
    exact List.isEmpty_iff_length_eq_zero.mp empty
  exact Nat.succ_ne_zero n (Nat.size_eq_zero.mp size0)

private theorem pair_nonempty (a b : List Bool) : (pair a b).isEmpty = false := by
  apply Bool.eq_false_of_not_eq_true
  intro empty
  have length0 := List.isEmpty_iff_length_eq_zero.mp empty
  rw [pair_length] at length0
  omega

/-- The word protocol performs the same state transition as the depth-first interpreter. -/
theorem indexedReadoutWordStep_eq {circuit : ParallelBitCircuit}
    {literals : Fin circuit.literalCount → Bool} {state next : ParallelReadState circuit.width}
    (step : circuit.readStep literals state = some next) :
    indexedReadoutWordStep state.code (circuit.readoutAnswer literals state) = next.code := by
  cases state with
  | read layer wire stack =>
    cases layer with
    | zero =>
      simp only [ParallelBitCircuit.readStep, Option.some.injEq] at step
      subst next
      simp [indexedReadoutWordStep, ParallelReadState.code, ParallelBitCircuit.readoutAnswer,
        makeReturnWord]
    | succ layer =>
      by_cases h : layer < circuit.depth
      · cases gate_eq : circuit.gate ⟨layer, h⟩ wire <;>
          simp only [ParallelBitCircuit.readStep, dite_eq_left h, gate_eq, Option.some.injEq]
            at step <;> subst next <;>
          simp [indexedReadoutWordStep, ParallelBitCircuit.readoutAnswer, h, gate_eq,
            ParallelReadState.code, ParallelBitGate.code, ParallelReadFrame.code,
            binaryAddressPred_bits, parallelStackCode_cons, expandGateWord, makeReadWord,
            makeReturnWord, positiveBits_nonempty]
      · simp only [ParallelBitCircuit.readStep, dite_eq_right h, Option.some.injEq] at step
        subst next
        simp [indexedReadoutWordStep, ParallelBitCircuit.readoutAnswer, h, ParallelReadState.code,
          expandGateWord, makeReturnWord, positiveBits_nonempty]
  | ret bit stack =>
    cases stack with
    | nil => simp [ParallelBitCircuit.readStep] at step
    | cons frame remainder =>
      cases frame <;> simp only [ParallelBitCircuit.readStep, Option.some.injEq] at step <;>
        subst next <;>
        simp [indexedReadoutWordStep, ParallelReadState.code, ParallelReadFrame.code,
          parallelStackCode_cons, continueReturnWord, makeReadWord, makeReturnWord, pair_nonempty]

end RelativizedClasses
