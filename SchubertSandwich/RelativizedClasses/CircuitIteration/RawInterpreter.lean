import SchubertSandwich.RelativizedClasses.CircuitIteration.RegisterWords
import SchubertSandwich.LinearProgramming.Vectors.Loop

/-! # Total polynomial-time reading of dense layered circuit words -/

namespace RelativizedClasses.CircuitIteration

open Complexity Encodings LinearProgramming Function

/-- The input state of a serialized orbit. The raw bit count is available even for malformed
words, so it controls the timer and state widths without any unbounded numeric decoding. -/
def rawOrbitStart (bits : List Bool) : List Bool := pairFst (pairSnd bits)

/-- The accept index is clipped at the state width, with the boundary reading a false bit. -/
def rawOrbitAcceptIndex (bits : List Bool) : ℕ :=
  min (Nat.fromBitsLE (pairSnd (pairSnd bits))) (rawOrbitStart bits).length

private def rawLayerDims (bits : List Bool) : List Bool :=
  pairSnd (pairSnd (pairFst (pairFst bits)))

/-- Clip the depth at the input length to obtain a unary polynomial-time parameter. -/
def rawOrbitDepth (bits : List Bool) : ℕ :=
  min (Nat.fromBitsLE (pairFst (rawLayerDims bits))) bits.length

/-- The working layer width is clipped at the input length. -/
def rawOrbitWidth (bits : List Bool) : ℕ :=
  min (Nat.fromBitsLE (pairSnd (rawLayerDims bits))) bits.length

/-- The gate records are densely stored in consecutive layer order. -/
def rawOrbitGates (bits : List Bool) : List Bool := pairSnd (pairFst bits)

/-- The initializer is read in polynomial time on all inputs. -/
theorem rawOrbitStart_mem_FP : rawOrbitStart ∈ FP :=
  mem_FP_comp pairSnd_mem_FP pairFst_mem_FP

/-- The clipped accept index is polynomial time in unary. -/
theorem rawOrbitAcceptIndex_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => rawOrbitAcceptIndex (Z z)) := by
  have hs := mem_FP_comp hZ pairSnd_mem_FP
  have hb := mem_FP_comp hs pairSnd_mem_FP
  have hstart := mem_FP_comp (f := Z) (g := rawOrbitStart) hZ rawOrbitStart_mem_FP
  exact UnaryFn.fromBitsLE_min hb (UnaryFn.length hstart)

private theorem rawLayerDims_mem_FP : rawLayerDims ∈ FP :=
  mem_FP_comp (mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairSnd_mem_FP)
    pairSnd_mem_FP

private theorem rawOrbitDepth_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => rawOrbitDepth (Z z)) := by
  have hd := mem_FP_comp hZ rawLayerDims_mem_FP
  exact UnaryFn.fromBitsLE_min (mem_FP_comp hd pairFst_mem_FP) (UnaryFn.length hZ)

private theorem rawOrbitWidth_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => rawOrbitWidth (Z z)) :=
  UnaryFn.fromBitsLE_min (mem_FP_comp (mem_FP_comp hZ rawLayerDims_mem_FP) pairSnd_mem_FP)
    (UnaryFn.length hZ)

private theorem rawOrbitGates_mem_FP : rawOrbitGates ∈ FP :=
  mem_FP_comp pairFst_mem_FP pairSnd_mem_FP

/-- On a canonical instance the initial state is the encoded bit vector. -/
theorem rawOrbitStart_code (ins : OrbitInstance) :
    rawOrbitStart ins.code = List.ofFn ins.start := by
  simp only [rawOrbitStart, OrbitInstance.code, pairFst_pair, pairSnd_pair]

/-- On a canonical instance the accept field selects the designated coordinate. -/
theorem rawOrbitAcceptIndex_code (ins : OrbitInstance) :
    rawOrbitAcceptIndex ins.code = ins.accept.val := by
  rw [rawOrbitAcceptIndex, rawOrbitStart_code, List.length_ofFn, OrbitInstance.code, pairSnd_pair,
    pairSnd_pair, Nat.fromBitsLE_bits, min_eq_left ins.accept.isLt.le]

private theorem gateCount_le_code (ins : OrbitInstance) :
    ins.circuit.depth * ins.circuit.width ≤ ins.code.length := by
  simp only [OrbitInstance.code, pair_length, bitstringListCode, List.length_replicate,
    OrbitInstance.gateCodes, List.length_ofFn]
  omega

private theorem rawOrbitDepth_code (ins : OrbitInstance) :
    rawOrbitDepth ins.code = ins.circuit.depth := by
  have hw : 0 < ins.circuit.width := (Nat.zero_lt_of_lt ins.accept.isLt).trans_le
    ins.circuit.literalCount_le
  have hd := (Nat.le_mul_of_pos_right ins.circuit.depth hw).trans (gateCount_le_code ins)
  simp only [rawOrbitDepth, rawLayerDims, OrbitInstance.code, ParallelBitCircuit.dimensions,
    pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits]
  exact min_eq_left hd

private theorem rawOrbitWidth_code (ins : OrbitInstance) (h : 0 < ins.circuit.depth) :
    rawOrbitWidth ins.code = ins.circuit.width := by
  have hw := (Nat.le_mul_of_pos_left ins.circuit.width h).trans (gateCount_le_code ins)
  simp only [rawOrbitWidth, rawLayerDims, OrbitInstance.code, ParallelBitCircuit.dimensions,
    pairFst_pair, pairSnd_pair, Nat.fromBitsLE_bits]
  exact min_eq_left hw

private theorem iterate_pairSnd_body (xs : List (List Bool)) (j : ℕ) :
    pairSnd^[j] (bitstringListBody xs) = bitstringListBody (xs.drop j) := by
  induction j generalizing xs with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      have hempty : pairSnd (bitstringListBody []) = bitstringListBody [] := rfl
      rw [hempty]
      simpa only [List.drop_nil] using ih []
    | cons entry tail =>
      have hcons : bitstringListBody (entry :: tail) = pair entry (bitstringListBody tail) := by
        simp only [bitstringListBody, List.flatMap_cons, pair, List.append_nil]
      rw [hcons, pairSnd_pair, ih, List.drop_succ_cons]

private theorem bitstringListAt_code (xs : List (List Bool)) (j : ℕ) (h : j < xs.length) :
    bitstringListAt (bitstringListCode xs) j = xs[j] := by
  rw [bitstringListAt, bitstringListCode, pairSnd_pair, iterate_pairSnd_body]
  have hsplit : xs.drop j = xs[j] :: xs.drop (j + 1) := List.drop_eq_getElem_cons h
  rw [hsplit]
  have hcons : bitstringListBody (xs[j] :: xs.drop (j + 1)) =
      pair xs[j] (bitstringListBody (xs.drop (j + 1))) := by
    simp only [bitstringListBody, List.flatMap_cons, pair, List.append_nil]
  rw [hcons, pairFst_pair]

private theorem rawOrbitGate_code (ins : OrbitInstance)
    (layer : Fin ins.circuit.depth) (wire : Fin ins.circuit.width) :
    bitstringListAt (rawOrbitGates ins.code) (layer.val * ins.circuit.width + wire.val) =
      (ins.circuit.gate layer wire).code := by
  let i := finProdFinEquiv (layer, wire)
  have hi : i.val < ins.gateCodes.length := by
    rw [OrbitInstance.gateCodes, List.length_ofFn]
    exact i.isLt
  rw [rawOrbitGates, OrbitInstance.code, pairFst_pair, pairSnd_pair]
  have hindex : i.val = layer.val * ins.circuit.width + wire.val := by
    change wire.val + ins.circuit.width * layer.val = _
    ac_rfl
  rw [← hindex, bitstringListAt_code _ _ hi]
  change (List.ofFn (fun j : Fin (ins.circuit.depth * ins.circuit.width) =>
    (ins.circuit.gate (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2).code))[i.val]'(
      by rw [List.length_ofFn]; exact i.isLt) = _
  rw [List.getElem_ofFn]
  change (ins.circuit.gate (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2).code = _
  rw [show finProdFinEquiv.symm i = (layer, wire) from Equiv.symm_apply_apply _ _]

/-- Evaluate one layer of a dense circuit on a completed preceding bit vector. -/
def rawOrbitLayer (evalGate : ℕ → List Bool → List Bool → Bool)
    (code : List Bool) (layer : ℕ) (prior : List Bool) : List Bool :=
  let width := rawOrbitWidth code
  (List.range width).map fun j =>
    evalGate width prior (bitstringListAt (rawOrbitGates code) (layer * width + j))

/-- Evaluate the dense circuit, starting with the state word and returning the same width.
Depth zero returns the state unchanged at that width. -/
def rawOrbitSuccessor (evalGate : ℕ → List Bool → List Bool → Bool)
    (code prior : List Bool) : List Bool :=
  let width := (rawOrbitStart code).length
  if rawOrbitDepth code = 0 then blockOf width prior 0
  else blockOf width
    (loopN (rawOrbitLayer evalGate code) (rawOrbitDepth code)
      (blockOf (rawOrbitWidth code) prior 0)) 0

/-- The successor always returns the declared state width. -/
theorem rawOrbitSuccessor_length (gate : ℕ → List Bool → List Bool → Bool)
    (code prior : List Bool) :
    (rawOrbitSuccessor gate code prior).length = (rawOrbitStart code).length := by
  unfold rawOrbitSuccessor
  split <;> exact length_blockOf _ _ _

/-- A polynomial-time gate interpreter evaluates the full dense circuit in polynomial time. -/
theorem rawOrbitSuccessor_mem_FP (evalGate : ℕ → List Bool → List Bool → Bool)
    (hgate : ∀ {W : List Bool → ℕ} {Prior Inst : List Bool → List Bool},
      UnaryFn W → Prior ∈ FP → Inst ∈ FP →
        FPPred (fun z => evalGate (W z) (Prior z) (Inst z) = true))
    {Code Prior : List Bool → List Bool} (hCode : Code ∈ FP) (hPrior : Prior ∈ FP) :
    (fun z => rawOrbitSuccessor evalGate (Code z) (Prior z)) ∈ FP := by
  let ctx := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hCode₂ := mem_FP_comp ctx hCode
  have hPrior₂ := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hW := rawOrbitWidth_unary hCode₂
  have hstep : (fun q => rawOrbitLayer evalGate (Code (pairFst (pairFst q)))
        (pairSnd q).length (pairSnd (pairFst q))) ∈ FP := by
    have hI : UnaryFn (fun v => (pairSnd (pairFst v)).length) :=
      UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
    have hW' := hW.comp pairFst_mem_FP
    have hindex := (hI.mul hW').add UnaryFn.index
    have hGateCodes := mem_FP_comp (mem_FP_comp pairFst_mem_FP hCode₂) rawOrbitGates_mem_FP
    have heval := hgate hW' (mem_FP_comp pairFst_mem_FP hPrior₂)
      (bitstringListAt_mem_FP hGateCodes hindex)
    refine bitwise_mem_FP hW.mem_FP (FPPred.flag_mem_FP heval) ?_
    intro x j
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate,
      Bool.decide_coe]
  have hn := rawOrbitDepth_unary hCode
  have hw := rawOrbitWidth_unary hCode
  have hloop := loopN_mem_FP (step := fun z => rawOrbitLayer evalGate (Code z))
    hstep (blockOf_mem_FP hw hPrior (UnaryFn.const 0)) hn hw
    (fun z j s _ => by simp only [rawOrbitLayer, List.length_map, List.length_range])
    (fun z => length_blockOf _ _ _)
  have hsize := UnaryFn.length (mem_FP_comp hCode rawOrbitStart_mem_FP)
  exact FPPred.ite_mem_FP (FPPred.eq hn (UnaryFn.const 0))
    (blockOf_mem_FP hsize hPrior (UnaryFn.const 0))
    (blockOf_mem_FP hsize hloop (UnaryFn.const 0))

private theorem blockOf_initial {w : ℕ} (f : Fin w → Bool) (width : ℕ) :
    blockOf width (List.ofFn f) 0 = List.ofFn (fun i : Fin width =>
      if hi : i.val < w then f ⟨i.val, hi⟩ else false) := by
  apply List.ext_getElem
  · rw [length_blockOf, List.length_ofFn]
  · intro i hi _
    have hib : i < width := by simpa only [length_blockOf] using hi
    have h := blockOf_getD (List.ofFn f) 0 i hib
    rw [Nat.zero_mul, Nat.zero_add, List.getElem?_eq_getElem hi, Option.getD_some] at h
    rw [h, List.getElem_ofFn]
    by_cases hj : i < w
    · rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using hj),
        Option.getD_some, List.getElem_ofFn, dite_eq_left hj]
    · rw [List.getElem?_eq_none (by simpa only [List.length_ofFn] using Nat.le_of_not_gt hj),
        Option.getD_none, dite_eq_right hj]

private theorem rawOrbitLayers_code (gateEval : ℕ → List Bool → List Bool → Bool)
    (hgate : ∀ {w} (prior : Fin w → Bool) (gate : ParallelBitGate w),
      gateEval w (List.ofFn prior) gate.code = gate.eval prior)
    (ins : OrbitInstance) (state : Fin ins.circuit.literalCount → Bool)
    (hd : 0 < ins.circuit.depth) :
    ∀ j ≤ ins.circuit.depth,
      loopN (rawOrbitLayer gateEval ins.code) j
        (blockOf (rawOrbitWidth ins.code) (List.ofFn state) 0) =
      List.ofFn (ins.circuit.layer state j) := by
  intro j
  induction j with
  | zero =>
    intro _
    rw [loopN_zero, rawOrbitWidth_code ins hd, blockOf_initial]
    rfl
  | succ j ih =>
    intro hj
    rw [loopN_succ, ih (by omega)]
    unfold rawOrbitLayer
    rw [rawOrbitWidth_code ins hd]
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, List.length_ofFn]
    · intro i hi _
      have hi' : i < ins.circuit.width := by
        simpa only [List.length_map, List.length_range] using hi
      have hj' : j < ins.circuit.depth := by omega
      rw [List.getElem_map, List.getElem_range, rawOrbitGate_code ins ⟨j, hj'⟩ ⟨i, hi'⟩,
        hgate, List.getElem_ofFn]
      simp only [ParallelBitCircuit.layer, dite_eq_left hj']

/-- The raw interpreter computes the simultaneous successor on each canonical circuit word. -/
theorem rawOrbitSuccessor_code (gateEval : ℕ → List Bool → List Bool → Bool)
    (hgate : ∀ {w} (prior : Fin w → Bool) (gate : ParallelBitGate w),
      gateEval w (List.ofFn prior) gate.code = gate.eval prior)
    (ins : OrbitInstance) (state : Fin ins.circuit.literalCount → Bool) :
    rawOrbitSuccessor gateEval ins.code (List.ofFn state) = List.ofFn (ins.next state) := by
  unfold rawOrbitSuccessor
  rw [rawOrbitStart_code, List.length_ofFn, rawOrbitDepth_code]
  by_cases hd : ins.circuit.depth = 0
  · rw [ite_eq_left hd, blockOf_initial]
    apply congrArg List.ofFn
    funext i
    unfold OrbitInstance.next ParallelBitCircuit.eval
    rw [hd]
    simp only [ParallelBitCircuit.layer, Fin.val_castLE, Fin.val_cast, dite_eq_left i.isLt]
  · rw [ite_eq_right hd, rawOrbitLayers_code gateEval hgate ins state (Nat.pos_of_ne_zero hd)
      _ le_rfl, blockOf_initial]
    apply congrArg List.ofFn
    funext i
    unfold OrbitInstance.next ParallelBitCircuit.eval
    rw [dite_eq_left (i.isLt.trans_le ins.circuit.literalCount_le)]
    rfl

end RelativizedClasses.CircuitIteration
