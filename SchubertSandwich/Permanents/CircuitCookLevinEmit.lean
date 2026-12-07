import SchubertSandwich.Permanents.CircuitCookLevinTrace
import SchubertSandwich.Permanents.MatrixCNFEncode

/-! # Uniform emission of gate equations

To write the circuit formula it suffices to write one gate's clauses at
a time, with their positions given in unary.
-/

namespace Permanents

open Complexity Complexity.SAT

/-- Read a gate from the ordered schedule, with a fixed default outside its range. -/
def circuitGateAt (gates : List CircuitGate) (index : ℕ) : CircuitGate :=
  gates[index]?.getD (.constant false)

/-- Serializing the equations is concatenation over the successive gate indices. -/
theorem circuitGateCNF_encode_range (width : ℕ) (gates : List CircuitGate) :
    (circuitGateCNF width gates).encode =
      (List.range gates.length).flatMap fun j =>
        ((circuitGateAt gates j).clauses (width + j)).encode := by
  induction gates generalizing width with
  | nil => rfl
  | cons gate rest ih =>
      have hstep (j : ℕ) :
          (circuitGateAt (gate :: rest) j.succ).clauses (width + j.succ) =
            (circuitGateAt rest j).clauses (width + 1 + j) := by
        simp only [circuitGateAt, List.getElem?_cons_succ]
        congr 1
        omega
      simp only [circuitGateCNF, CNF.encode_append, ih, List.length_cons,
        List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, hstep]
      rfl

/-- A unit clause is polynomial-time writable when its literal is. -/
theorem LiteralFn.unitClause_mem_FP {literal : List Bool → Lit} (h : LiteralFn literal) :
    (fun z => CNF.encode [[literal z]]) ∈ FP := by
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP h.encode (constFn_mem_FP [true, false])) ?_
  intro z
  simp only [CNF.encode_cons, CNF.encode_nil, List.append_nil]

/-- The gate encoder branches between a constant gate and two signed input wires. -/
theorem circuitGateClauses_branch_mem_FP {isConstant : List Bool → Prop}
    [DecidablePred isConstant] (hconstant : FPPred isConstant)
    {constant : List Bool → Bool} (hc : (fun z => [constant z]) ∈ FP)
    {left right : List Bool → Lit} (hl : LiteralFn left) (hr : LiteralFn right)
    {index : List Bool → ℕ} (hi : UnaryFn index) :
    (fun z => ((if isConstant z then CircuitGate.constant (constant z)
      else CircuitGate.or (left z) (right z)).clauses (index z)).encode) ∈ FP := by
  have hunit : LiteralFn (fun z => ⟨constant z, index z⟩) := ⟨hc, hi⟩
  refine mem_FP_of_eq (FPPred.ite_mem_FP hconstant hunit.unitClause_mem_FP
    (orGateClauses_encode_mem_FP hi hl hr)) ?_
  intro z
  by_cases hb : isConstant z <;> simp [hb, CircuitGate.clauses]

/-- Uniformly writing each single gate writes the entire ordered circuit in FP. -/
theorem circuitGateCNF_encode_mem_FP {width : List Bool → ℕ}
    {gates : List Bool → List CircuitGate} (hs : UnaryFn fun x => (gates x).length)
    (hgate : (fun z =>
      let x := pairFst z
      let index := (pairSnd z).length
      ((circuitGateAt (gates x) index).clauses (width x + index)).encode) ∈ FP) :
    (fun x => (circuitGateCNF (width x) (gates x)).encode) ∈ FP := by
  refine mem_FP_of_eq (flatMap_range_mem_FP hgate hs.mem_FP) ?_
  intro z
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, circuitGateCNF_encode_range]

end Permanents
