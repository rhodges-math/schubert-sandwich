import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualWorkerStep
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.VirtualSymbolRequests

/-! # The compact initial state and read request of an indexed machine -/

namespace RelativizedClasses

open Complexity CircuitIteration Encodings

/-- The materialized mathematical request is a small header followed by the virtual literal tape. -/
def indexedWorkerHeader (shape : List Bool) (index : ℕ) : List Bool :=
  pair (pair shape index.bits) []

/-- The source machine sees exactly its usual input format. -/
theorem indexedReadRequest_eq_header (shape : List Bool) (index : ℕ) (literals : List Bool) :
    indexedReadRequest shape index literals = indexedWorkerHeader shape index ++ literals := by
  simp [indexedReadRequest, indexedWorkerHeader, pair]

/-- The initial machine needs only a zero binary head and blank writable tapes. -/
noncomputable def virtualWorkerStart {k : ℕ} (M : TM k) (width : ℕ) : List Bool :=
  pair [] (windowStateBits M (M.initCfg []) width)

/-- The initial bounded state is polynomial-time writable in its workspace allowance. -/
theorem virtualWorkerStart_mem_FP {k : ℕ} (M : TM k) {W : List Bool → ℕ} (hw : UnaryFn W) :
    (fun z => virtualWorkerStart M (W z)) ∈ FP :=
  mem_FP_pair (constFn_mem_FP []) (windowInitialBits_mem_FP M hw (constFn_mem_FP []))

/-- The virtual initialization places the old input field on the dummy tape. -/
theorem virtualWorkerStart_spec {k : ℕ} (M : TM k) (width : ℕ) :
    virtualWorkerStart M width =
      pair (VirtualInputCfg.init M).inputHead.bits
        (windowStateBits M ((VirtualInputCfg.init M).withInputTape (Tape.init [])) width) := rfl

/-- A leading true tag returns the verdict. A false tag options the symbol or literal index. -/
noncomputable def virtualWorkerView {k : ℕ} (M : TM k) (header : List Bool)
    (length worker : List Bool) : List Bool :=
  let bits := pairSnd worker
  let halted := bits[controlWire (M.stateEquiv M.qhalt).val]?.getD false
  if halted then [true, bits[0]?.getD false]
  else false :: (virtualSymbolRequest header (Nat.fromBitsLE length)
      (Nat.fromBitsLE (pairFst worker))).code

/-- Read the next action in polynomial time from a compact machine and header. -/
theorem virtualWorkerView_mem_FP {k : ℕ} (M : TM k) {H L W : List Bool → List Bool}
    (hH : H ∈ FP) (hL : L ∈ FP) (hW : W ∈ FP) :
    (fun z => virtualWorkerView M (H z) (L z) (W z)) ∈ FP := by
  have hbits := mem_FP_comp hW pairSnd_mem_FP
  have hhalt := FPPred.getBit hbits (UnaryFn.const (controlWire (M.stateEquiv M.qhalt).val))
  have hret := Cobham.appendFn_mem_FP (constFn_mem_FP [true])
    (getBit_mem_FP hbits (UnaryFn.const 0))
  have hrequest := virtualSymbolRequest_mem_FP hH hL (mem_FP_comp hW pairFst_mem_FP)
  exact FPPred.ite_mem_FP hhalt hret (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) hrequest)

private theorem worker_state_haltBit {k : ℕ} (M : TM k) (cfg : Cfg k M.Q) (width : ℕ) :
    (windowStateBits M cfg width)[controlWire (M.stateEquiv M.qhalt).val]?.getD false =
      decide (cfg.state = M.qhalt) := by
  let i := windowPortEquiv k _ width (.inr (.inl (M.stateEquiv M.qhalt)))
  have hi : i.val = controlWire (M.stateEquiv M.qhalt).val := windowPortEquiv_control _ _ _ _
  rw [← hi, windowStateBits_lookup, windowStateWires, Equiv.symm_apply_apply]
  apply Bool.eq_iff_iff.mpr
  simp only [windowPortValue, decide_eq_true_eq, Equiv.apply_eq_iff_eq]

/-- The symbolic machine can determine a pending literal address without reading any literal. -/
theorem virtualWorkerView_spec {k : ℕ} (M : TM k) (cfg : VirtualInputCfg k M.Q) (fake : Tape)
    (header : List Bool) (length width : ℕ) :
    virtualWorkerView M header length.bits
      (pair cfg.inputHead.bits (windowStateBits M (cfg.withInputTape fake) width)) =
    if cfg.state = M.qhalt then [true, decide (cfg.output.cells 1 = Γ.one)]
    else false :: (virtualSymbolRequest header length cfg.inputHead).code := by
  unfold virtualWorkerView
  simp only [pairSnd_pair, pairFst_pair, worker_state_haltBit, Nat.fromBitsLE_bits,
    decide_eq_true_eq]
  change (if cfg.state = M.qhalt then _ else _) = _
  split
  · rename_i h
    have hi : ((windowPortEquiv k (Fintype.card M.Q) width) (.inl 0)).val = 0 := rfl
    rw [← hi, windowStateBits_lookup, windowStateWires_at_verdict]
    simp only [TM.halted, VirtualInputCfg.withInputTape, h, true_and]
  · rfl

end RelativizedClasses
