import SchubertSandwich.Permanents.CircuitCookLevinVerifierCode

/-! # Polynomial-time writing of verifier circuits

The indexed writer emits the initial, transition and verdict gates of the
same circuit whose evaluation was proved against the machine trace.
-/

namespace Permanents

open Complexity Complexity.SAT Tableau

private theorem circuitVerdictGate_mem_FP (machine : NTM 1)
    {inputs steps output : List Bool → ℕ}
    (hi : UnaryFn inputs) (ht : UnaryFn steps) (hout : UnaryFn output) :
    (fun z => ((circuitVerdictGate machine (steps z + 2) (inputs z) (steps z)).clauses
      (output z)).encode) ∈ FP := by
  let c := UnaryFn.const
  let states := c (Fintype.card machine.Q)
  let halted := c (stateIdx machine machine.qhalt)
  let fields : List Bool → CircuitSignalFields := fun _ => ⟨2, 2, 1, 1⟩
  have hfields : CircuitSignalFieldsFn fields := ⟨c 2, c 2, c 1, c 1⟩
  have hp := ht.add (c 2)
  have hcell := hfields.index_unary states hp
  have hleft := (circuitRunWireAt_mem_FP machine hp hi ht halted).neg
  have hright := (circuitRunWireAt_mem_FP machine hp hi ht hcell).neg
  refine mem_FP_of_eq (orGateClauses_encode_mem_FP hout hleft hright) fun z => ?_
  have hl := circuitRunWireAt_eq machine (steps z + 2) (inputs z) (steps z)
    (.state machine.qhalt) trivial
  have hr := circuitRunWireAt_eq machine (steps z + 2) (inputs z) (steps z)
    (.cell 2 1 Γ.one) (by change 1 < steps z + 2; omega)
  change (orGateClauses (output z)
      (circuitComplement (circuitRunWireAt machine (steps z + 2) (inputs z) (steps z)
        (stateIdx machine machine.qhalt)))
      (circuitComplement (circuitRunWireAt machine (steps z + 2) (inputs z) (steps z)
        ((fields z).index (Fintype.card machine.Q) (steps z + 2))))).encode = _
  change circuitRunWireAt machine (steps z + 2) (inputs z) (steps z)
    (stateIdx machine machine.qhalt) = _ at hl
  change circuitRunWireAt machine (steps z + 2) (inputs z) (steps z)
    ((fields z).index (Fintype.card machine.Q) (steps z + 2)) = _ at hr
  rw [hl, hr]
  rfl

/-- The gate at an arbitrary verifier-circuit index can be emitted in FP. -/
theorem circuitVerifierGateAt_mem_FP (machine : NTM 1)
    {fixedInput : List Bool → Assignment} {inputs steps index output : List Bool → ℕ}
    (hf : fixedInput ∈ FP) (hi : UnaryFn inputs) (ht : UnaryFn steps)
    (hj : UnaryFn index) (hout : UnaryFn output) :
    (fun z => ((circuitVerifierGateAt machine (fixedInput z) (inputs z) (steps z)
      (index z)).clauses (output z)).encode) ∈ FP := by
  let c := UnaryFn.const
  have hp := ht.add (c 2)
  have hsignals := circuitSignalCount_unary machine hp
  have hstride := circuitStepStride_unary machine hp
  have hfirst := hsignals.add (c 2)
  have hlayer := hsignals.mul hstride
  have hrun := hfirst.add (ht.mul hlayer)
  have hrest := hj.sub hfirst
  have hlocal := hrest.mod hlayer
  have hstep := hrest.div hlayer
  have hsignal := hlocal.div hstride
  have hoff := hlocal.mod hstride
  have hinit := circuitInitialGateAt_mem_FP (c (Fintype.card machine.Q))
    (c (stateIdx machine machine.qstart)) hp hi hj hout hf
  have htransition := orGateClauses_encode_mem_FP hout
    (circuitStepGateLeft_mem_FP machine hp hi hstep hsignal hoff)
    (circuitStepGateRight_mem_FP machine hp hi hstep hsignal hoff)
  have hverdict := circuitVerdictGate_mem_FP machine hi ht hout
  have hdefault := (LiteralFn.mkIndex false hout).unitClause_mem_FP
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.lt hj hfirst) hinit
    (FPPred.ite_mem_FP (FPPred.lt hj hrun) htransition
      (FPPred.ite_mem_FP (FPPred.eq hj hrun) hverdict hdefault))) fun z => ?_
  simp only [circuitVerifierGateAt, circuitStepAddress]
  split_ifs <;> rfl

/-- The total assignment width of the verifier circuit is effective in unary. -/
theorem verifierCircuit_width_unary (machine : NTM 1)
    {fixedInput : List Bool → Assignment} {inputs steps : List Bool → ℕ}
    (hi : UnaryFn inputs) (ht : UnaryFn steps) :
    UnaryFn fun z => (verifierCircuit machine (fixedInput z) (inputs z) (steps z)).width := by
  have hp := ht.add (UnaryFn.const 2)
  refine ((circuitRunWidth_unary machine hp hi ht).add (UnaryFn.const 1)).of_eq fun z => ?_
  simp only [BooleanCircuit.width, verifierCircuit, List.length_append, List.length_singleton,
    ← Nat.add_assoc, circuitRunGates_width]

/-- Writing the complete verifier formula, including its accepting literal, is polynomial time. -/
theorem verifierCircuit_cnf_mem_FP (machine : NTM 1)
    {fixedInput : List Bool → Assignment} {inputs steps : List Bool → ℕ}
    (hf : fixedInput ∈ FP) (hi : UnaryFn inputs) (ht : UnaryFn steps) :
    (fun z => (verifierCircuit machine (fixedInput z) (inputs z) (steps z)).cnf.encode) ∈ FP := by
  let circuit z := verifierCircuit machine (fixedInput z) (inputs z) (steps z)
  have hp := ht.add (UnaryFn.const 2)
  have hsize : UnaryFn fun z => (circuit z).gates.length :=
    ((circuitRunGates_length_unary machine (fixedInput := fixedInput) hp hi ht).add
      (UnaryFn.const 1)).of_eq fun z => by
        simp only [circuit, verifierCircuit, List.length_append, List.length_singleton]
  have hj := UnaryFn.length pairSnd_mem_FP
  have hi' := hi.comp pairFst_mem_FP
  have ht' := ht.comp pairFst_mem_FP
  have hf' := mem_FP_comp pairFst_mem_FP hf
  have hgate : (fun z =>
      let x := pairFst z
      let j := (pairSnd z).length
      ((circuitGateAt (circuit x).gates j).clauses (inputs x + j)).encode) ∈ FP := by
    refine mem_FP_of_eq (circuitVerifierGateAt_mem_FP machine hf' hi' ht' hj (hi'.add hj)) ?_
    intro z
    simp only [Function.comp_def, circuit, circuitVerifierGateAt_eq]
  have hbody := circuitGateCNF_encode_mem_FP hsize hgate
  have hlast : LiteralFn (fun z => (circuit z).output) :=
    LiteralFn.mkIndex false (circuitRunWidth_unary machine hp hi ht)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP hbody hlast.unitClause_mem_FP) ?_
  intro z
  exact (CNF.encode_append _ _).symm

end Permanents
