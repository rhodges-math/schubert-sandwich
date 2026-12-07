import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PreparedVirtualWindow
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.BinaryAddressArithmetic

/-! # Executing one compact Turing-machine step with a virtual input head -/

namespace RelativizedClasses

open Complexity CircuitIteration LinearProgramming

/-- Use the transition circuit on the bounded writable tapes, and move the real head counter
according to the direction recorded by the substitute input tape. -/
noncomputable def virtualWorkerStep {k : ℕ} (machine : TM k) (width : ℕ)
    (symbol worker : List Bool) : List Bool :=
  let states := Fintype.card machine.Q
  let before := preparedVirtualWindow k states width symbol (pairSnd worker)
  let after := rawOrbitSuccessor readGate (windowOrbitCode machine width []) before
  let head := pairFst worker
  let head' := if after[cellWire states width k 0 0]?.getD false then binaryAddressPred head
    else if after[cellWire states width k 2 0]?.getD false then (Nat.fromBitsLE head + 1).bits
    else head
  pair head' after

/-- The recorded machine step runs in polynomial time in the small state window, even with a
binary virtual head whose value is much larger than the window. -/
theorem virtualWorkerStep_mem_FP {k : ℕ} (machine : TM k) {W : List Bool → ℕ}
    {S D : List Bool → List Bool} (hw : UnaryFn W) (hS : S ∈ FP) (hD : D ∈ FP)
    (hpos : ∀ x, 0 < W x) : (fun x => virtualWorkerStep machine (W x) (S x) (D x)) ∈ FP := by
  have hb := preparedVirtualWindow_mem_FP machine hw hS (mem_FP_comp hD pairSnd_mem_FP)
  have hcode := windowOrbitCode_mem_FP machine hw (constFn_mem_FP []) hpos
  have ha := rawOrbitSuccessor_mem_FP readGate (fun hW hPrior hI => readGate_fpPred hW hPrior hI)
    hcode hb
  have hh := mem_FP_comp hD pairFst_mem_FP
  have haddr (q : ℕ) :
    UnaryFn (fun x => cellWire (Fintype.card machine.Q) (W x) k q 0) := by
    let c := UnaryFn.const
    exact (c (1 + Fintype.card machine.Q)).add
      ((c 0).add ((c 3).mul ((c q).add (hw.mul (c k)))))
  have hleft := FPPred.getBit ha (haddr 0)
  have hright := FPPred.getBit ha (haddr 2)
  have hdec := mem_FP_comp hh binaryAddressPred_mem_FP
  have hinc : (fun x => (Nat.fromBitsLE (pairFst (D x)) + 1).bits) ∈ FP :=
    mem_FP_of_eq (binaryAddressAdd_mem_FP hh (constFn_mem_FP (Nat.bits 1))) fun x => by
      simp only [Function.comp_apply, Nat.fromBitsLE_bits]
  exact mem_FP_pair (FPPred.ite_mem_FP hleft hdec (FPPred.ite_mem_FP hright hinc hh)) ha

private theorem boundedWindowRawStep {k width : ℕ} (machine : TM k) (cfg : Cfg k machine.Q)
    (hwidth : 1 < width) (hfit : FitsTableauWindow cfg width) :
    rawOrbitSuccessor readGate (windowOrbitCode machine width [])
      (windowStateBits machine cfg width) = windowStateBits machine (windowAdvance machine
        cfg) width := by
  rw [windowOrbitCode_code]
  let ins := windowOrbitInstance machine width []
  let state : Fin ins.circuit.literalCount → Bool := windowStateWires machine cfg width
  change rawOrbitSuccessor readGate ins.code (List.ofFn state) = _
  calc
    _ = List.ofFn (ins.next state) :=
      rawOrbitSuccessor_code readGate (fun prior gate => readGate_code prior gate) ins state
    _ = _ := congrArg List.ofFn (funext (windowCircuit_eval machine cfg hwidth hfit))

private theorem inputWindow_headBit {k width : ℕ} (M : TM k) (cfg : Cfg k M.Q)
    {i : ℕ} (hi : i < width) :
    (windowStateBits M cfg width)[cellWire (Fintype.card M.Q) width k i 0]?.getD false =
      decide (cfg.input.head = i) := by
  let port := (windowPortEquiv k (Fintype.card M.Q) width)
    (.inr (.inr ((inputTapeIndex k, ⟨i, hi⟩), 0)))
  have hp : port.val = cellWire (Fintype.card M.Q) width k i 0 :=
    windowPortEquiv_cell _ _ _ _ _ _
  rw [← hp, windowStateBits_lookup, windowStateWires, Equiv.symm_apply_apply]
  simp [windowPortValue, finiteTapeOf, inputTapeIndex]

/-- The previous synthetic input may be discarded. Only the next work tapes and virtual head
survive the simulated step. -/
theorem virtualWorkerStep_spec {k width : ℕ} (machine : TM k)
    (old new : VirtualInputCfg k machine.Q) (oldWindow : Tape) (symbol : Γ)
    (wide : 2 < width) (hfit : FitsTableauWindow (old.withSymbol symbol) width)
    (hstep : old.step machine symbol = some new) :
    let after := windowAdvance machine (old.withSymbol symbol)
    virtualWorkerStep machine width symbol.encode
        (pair old.inputHead.bits (windowStateBits machine (old.withInputTape oldWindow) width)) =
      pair new.inputHead.bits (windowStateBits machine (new.withInputTape after.input) width) := by
  obtain ⟨hsame, hmove⟩ := VirtualInputCfg.singleSymbol_step machine old new symbol hstep
  dsimp only
  let after := windowAdvance machine (old.withSymbol symbol)
  change _ = pair new.inputHead.bits (windowStateBits machine (new.withInputTape after.input) width)
  unfold virtualWorkerStep
  dsimp only
  rw [pairSnd_pair, pairFst_pair, preparedVirtualWindow_spec,
    boundedWindowRawStep machine (old.withSymbol symbol) (by omega) hfit]
  rw [inputWindow_headBit machine after (show 0 < width by omega), inputWindow_headBit machine
    after wide]
  have hshape : after = new.withInputTape after.input := hsame
  have hhead : moveAddress (smallHeadDirection after.input.head) old.inputHead = new.inputHead :=
    hmove
  dsimp only [after] at hshape hhead ⊢
  rw [← hshape, ← hhead]
  by_cases hleft : (windowAdvance machine (old.withSymbol symbol)).input.head = 0
  · simp [smallHeadDirection, hleft, binaryAddressPred_bits, moveAddress]
  · by_cases hright : (windowAdvance machine (old.withSymbol symbol)).input.head = 2
    · simp [smallHeadDirection, hright, Nat.fromBitsLE_bits, moveAddress]
    · simp [smallHeadDirection, hleft, hright, moveAddress]

end RelativizedClasses
