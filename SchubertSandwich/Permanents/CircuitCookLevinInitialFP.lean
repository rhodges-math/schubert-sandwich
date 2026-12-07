import SchubertSandwich.Permanents.CircuitCookLevinFieldFP
import SchubertSandwich.Permanents.CircuitCookLevinInitialCode

/-! # Polynomial-time writing of initial gates

The initial gate fields determine whether to write a constant or copy a
witness bit. A fixed prefix bit is read from the original input encoding.
-/

namespace Permanents

open Complexity Complexity.SAT

private theorem choose_bit_mem_FP {p : List Bool → Prop} [DecidablePred p]
    (hp : FPPred p) {a b : List Bool → Bool}
    (ha : (fun z => [a z]) ∈ FP) (hb : (fun z => [b z]) ∈ FP) :
    (fun z => [if p z then a z else b z]) ∈ FP :=
  mem_FP_of_eq (FPPred.ite_mem_FP hp ha hb) fun z => by by_cases h : p z <;> simp [h]

private theorem circuitInitialValue_mem_FP
    {start inputs : List Bool → ℕ} {fixedInput : List Bool → Assignment}
    {fields : List Bool → CircuitSignalFields}
    (hs : UnaryFn start) (hinput : fixedInput ∈ FP) (hi : UnaryFn inputs)
    (hf : CircuitSignalFieldsFn fields) :
    (fun z => [circuitInitialValue (start z) (fixedInput z) (inputs z) (fields z)]) ∈ FP := by
  let c := UnaryFn.const
  have hpos := hf.position.sub (c 1)
  have hlen := UnaryFn.length hinput
  have hbit := UnaryFn.ite (FPPred.getBit hinput hpos) (c 1) (c 0)
  have hbound := FPPred.lt (hpos.sub hlen) hi
  have hblank := (FPPred.eq (c 2) hf.symbol).flag_mem_FP
  exact choose_bit_mem_FP (FPPred.eq hf.kind (c 0))
    ((FPPred.eq hs hf.position).flag_mem_FP)
    (choose_bit_mem_FP (FPPred.eq hf.kind (c 1))
      ((FPPred.eq (c 0) hf.position).flag_mem_FP)
      (choose_bit_mem_FP (FPPred.eq hf.position (c 0))
        ((FPPred.eq (c 3) hf.symbol).flag_mem_FP)
        (choose_bit_mem_FP (FPPred.eq hf.tape (c 0)).not hblank
          (choose_bit_mem_FP (FPPred.lt hpos hlen)
            ((FPPred.eq hbit hf.symbol).flag_mem_FP)
            (choose_bit_mem_FP hbound (constFn_mem_FP [false]) hblank)))))

/-- Writing an initial gate's equations is polynomial-time in its effective fields. -/
theorem circuitInitialFieldsGate_mem_FP
    {start inputs output : List Bool → ℕ} {fixedInput : List Bool → Assignment}
    {fields : List Bool → CircuitSignalFields}
    (hs : UnaryFn start) (hinput : fixedInput ∈ FP) (hi : UnaryFn inputs)
    (hout : UnaryFn output) (hf : CircuitSignalFieldsFn fields) :
    (fun z => ((circuitInitialFieldsGate (start z) (fixedInput z)
      (inputs z) (fields z)).clauses (output z)).encode) ∈ FP := by
  let c := UnaryFn.const
  have hpos := hf.position.sub (c 1)
  have hlen := UnaryFn.length hinput
  have hindex := hpos.sub hlen
  have hread : FPPred fun z => circuitInitialReadsBit (fixedInput z) (inputs z) (fields z) :=
    (FPPred.eq hf.kind (c 2)).and ((FPPred.eq hf.tape (c 0)).and
      ((FPPred.lt (c 0) hf.position).and ((FPPred.le hlen hpos).and
        ((FPPred.lt hindex hi).and (FPPred.lt hf.symbol (c 2))))))
  have hwire : LiteralFn (fun z => circuitInitialBitWire (fixedInput z) (fields z)) :=
    ⟨(FPPred.eq hf.symbol (c 1)).flag_mem_FP, hindex⟩
  refine mem_FP_of_eq (circuitGateClauses_branch_mem_FP hread.not
    (circuitInitialValue_mem_FP hs hinput hi hf) hwire hwire hout) fun z => ?_
  by_cases hh : circuitInitialReadsBit (fixedInput z) (inputs z) (fields z) <;>
    simp [circuitInitialFieldsGate, hh]

/-- Writing the gate at an initial-segment index is polynomial time. -/
theorem circuitInitialGateAt_mem_FP
    {states start positions inputs index output : List Bool → ℕ}
    {fixedInput : List Bool → Assignment}
    (hstates : UnaryFn states) (hstart : UnaryFn start) (hpos : UnaryFn positions)
    (hin : UnaryFn inputs) (hi : UnaryFn index) (hout : UnaryFn output)
    (hfixed : fixedInput ∈ FP) :
    (fun z => ((circuitInitialGateAt (states z) (start z) (positions z) (fixedInput z)
      (inputs z) (index z)).clauses (output z)).encode) ∈ FP := by
  have hfields := circuitSignalFieldsAt_unary hstates hpos (hi.sub (UnaryFn.const 2))
  have hgate := circuitInitialFieldsGate_mem_FP hstart hfixed hin hout hfields
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.eq hi (UnaryFn.const 0))
    (LiteralFn.mkIndex true hout).unitClause_mem_FP
    (FPPred.ite_mem_FP (FPPred.eq hi (UnaryFn.const 1))
      (LiteralFn.mkIndex false hout).unitClause_mem_FP hgate)) ?_
  intro z
  by_cases hz : index z = 0 <;> by_cases h1 : index z = 1 <;>
    simp [circuitInitialGateAt, CircuitGate.clauses, hz, h1]

end Permanents
