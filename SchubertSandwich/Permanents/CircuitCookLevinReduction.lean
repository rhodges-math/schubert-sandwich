import SchubertSandwich.Permanents.CircuitCookLevinVerifierFP
import SchubertSandwich.Permanents.CountingCookLevinEncoding
import SchubertSandwich.Permanents.CircuitWitnessClauses

/-! # A parsimonious circuit reduction to CNF

Compile the polynomial-time verifier to a fixed-width Boolean circuit.
The finite CNF encoding adds one variable per gate, with a unique
assignment to those variables above every accepting input. Tautological
clauses include the unused witness variables in the resulting formula.
-/

namespace Permanents

open Complexity Complexity.SAT RelativizedClasses

/-- Parsimonious Cook–Levin ([AB09, Section 2.3]) for a deterministic polynomial-time verifier.
The CNF has one satisfying assignment for each accepted witness of the prescribed length. -/
theorem parsimonious_cookLevin (witnessBound : Polynomial ℕ) {verifier : Language}
    (hverifier : verifier ∈ P) :
    ∃ query : List Bool → List Bool, query ∈ FP ∧
      ∀ input, ∃ (width : ℕ) (formula : CNF), query input = boundedCNFCode width formula ∧
        Nonempty (FiniteSatisfyingAssignment width formula ≃
          {bits : Fin (witnessBound.eval input.length) → Bool //
            pair input (List.ofFn bits) ∈ verifier}) := by
  obtain ⟨machine, budget, hmachine, _⟩ := exists_singleTape_verifier hverifier
  have hfixed : delimit ∈ FP :=
    mem_FP_of_eq (mem_FP_pair id_mem_FP (constFn_mem_FP [])) fun input => by
      simp only [pair, List.append_nil, id_eq]
  let width (input : List Bool) := witnessBound.eval input.length
  have hwidth : UnaryFn width := polynomialLength_unary witnessBound
  have hsteps := cookLevinSteps_unary budget hfixed hwidth
  let circuit input := verifierCircuitFor machine budget input (width input)
  have hcwidth : UnaryFn fun input => (circuit input).width :=
    verifierCircuit_width_unary machine.toNTM hwidth hsteps
  have hcnf : (fun input => (circuit input).cnf.encode) ∈ FP :=
    verifierCircuit_cnf_mem_FP machine.toNTM hfixed hwidth hsteps
  let formula input := (circuit input).cnf ++ unusedWitnessClauses (circuit input).cnf (width input)
  have hformula : (fun input => (formula input).encode) ∈ FP :=
    mem_FP_of_eq (Cobham.appendFn_mem_FP hcnf (unusedWitnessClauses_code_mem_FP hcnf hwidth))
      fun input => (CNF.encode_append _ _).symm
  refine ⟨(fun input => boundedCNFCode (circuit input).width (formula input)),
    mem_FP_pair hcwidth.mem_FP hformula, fun input =>
      ⟨(circuit input).width, formula input, rfl, ⟨?_⟩⟩⟩
  exact (satisfyingAssignmentPadWitness (circuit input).cnf
    (width input) (circuit input).width).trans
    (verifierCircuitForSatisfyingEquiv machine budget hmachine input (width input))

/-- Every polynomial witness count has a parsimonious polynomial-time circuit reduction to SAT. -/
theorem sharpP_parsimonious_circuitCNF {f : List Bool → ℕ} (hf : f ∈ SharpP) :
    ∃ query : List Bool → List Bool, query ∈ FP ∧
      ∀ input, boundedCNFCount (query input) = f input := by
  classical
  obtain ⟨witnessBound, verifier, hverifier, hcount⟩ := hf
  obtain ⟨query, hquery, hpar⟩ := parsimonious_cookLevin witnessBound hverifier
  refine ⟨query, hquery, fun input => ?_⟩
  obtain ⟨width, formula, heq, ⟨equiv⟩⟩ := hpar input
  rw [heq, boundedCNFCount_code, hcount, countCNF, witnessCount, ← Fintype.card_subtype]
  exact Fintype.card_congr equiv

end Permanents
