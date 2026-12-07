import SchubertSandwich.Permanents.CountingCookLevinFP
import SchubertSandwich.Permanents.CountingCookLevinEquiv
import Complexitylib.SAT.Verifier

/-!
# Bounded CNF counts and the parsimonious Cook-Levin map

The intermediate wire is `pair (replicate width true) formula.encode`. Its value counts precisely
the declared finite assignments, whose reads past that width are false; malformed wires return zero.
-/

noncomputable section

namespace Permanents

open Complexity
open Complexity.SAT
open scoped Classical

/-- Pair the explicit unary assignment width with the existing SAT formula encoding. -/
def boundedCNFCode (width : ℕ) (formula : CNF) : List Bool :=
  pair (List.replicate width true) (CNF.encode formula)

/-- Count declared finite assignments of a canonical bounded-CNF wire, rejecting malformed data. -/
def boundedCNFCount (code : List Bool) : ℕ :=
  match CNF.decode? (pairSnd code) with
  | none => 0
  | some formula =>
      if code = boundedCNFCode (pairFst code).length formula then
        countCNF (pairFst code).length formula
      else 0

/-- A bounded-CNF wire counts exactly its declared finite satisfying assignments. -/
theorem boundedCNFCount_code (width : ℕ) (formula : CNF) :
    boundedCNFCount (boundedCNFCode width formula) = countCNF width formula := by
  simp only [boundedCNFCount, boundedCNFCode, pairSnd_pair, CNF.decode?_encode,
    pairFst_pair, List.length_replicate, ↓reduceIte]

/-- The counting reduction query, retaining the whole deterministic tableau box. -/
def countingCookLevinQuery (machine : TM 1) (budget witnessBound : Polynomial ℕ)
    (input : List Bool) : List Bool :=
  boundedCNFCode
    (cookLevinWitnessVariables (Fintype.card machine.Q) budget
      (delimit input) (witnessBound.eval input.length))
    (freeTableauCNF machine.toNTM
      (cookLevinSteps budget (delimit input) (witnessBound.eval input.length))
      (delimit input) (witnessBound.eval input.length))

/-- The whole bounded-CNF query is computed by a closed polynomial-time program. -/
theorem countingCookLevinQuery_mem_FP (machine : TM 1) (budget witnessBound : Polynomial ℕ) :
    countingCookLevinQuery machine budget witnessBound ∈ FP := by
  have hprefix : delimit ∈ FP := mem_FP_of_eq
    (mem_FP_pair id_mem_FP (constFn_mem_FP [])) fun input => by
      simp only [pair, List.append_nil, id_eq]
  have hwidth := RelativizedClasses.polynomialLength_unary witnessBound
  exact mem_FP_pair
    (cookLevinWitnessVariables_unary (Fintype.card machine.Q) budget hprefix hwidth).mem_FP
    (freeTableauCode_mem_FP machine.toNTM budget hprefix hwidth)

/-- The bounded-CNF query preserves the number of accepted fixed-width witnesses exactly. -/
theorem countingCookLevinQuery_count (machine : TM 1) (budget witnessBound : Polynomial ℕ)
    {verifier : Language} (hverifier : machine.DecidesInTime verifier budget.eval)
    (input : List Bool) :
    boundedCNFCount (countingCookLevinQuery machine budget witnessBound input) =
      RelativizedClasses.witnessCount verifier (witnessBound.eval input.length) input := by
  rw [countingCookLevinQuery, boundedCNFCount_code]
  exact freeTableau_count_witnessCount machine budget hverifier input _

/-- Machine-defined witness counts admit finite formulas with uniform FP encodings and widths. -/
theorem sharpP_parsimonious_formula {f : List Bool → ℕ} (hf : f ∈ RelativizedClasses.SharpP) :
    ∃ width : List Bool → ℕ, UnaryFn width ∧ ∃ formula : List Bool → CNF,
      (fun input => (formula input).encode) ∈ FP ∧
      ∀ input, countCNF (width input) (formula input) = f input := by
  obtain ⟨witnessBound, verifier, hverifier, hcount⟩ := hf
  obtain ⟨machine, budget, hmachine, _⟩ := exists_singleTape_verifier hverifier
  have hprefix : delimit ∈ FP := mem_FP_of_eq
    (mem_FP_pair id_mem_FP (constFn_mem_FP [])) fun input => by
      simp only [pair, List.append_nil, id_eq]
  have hwidth := RelativizedClasses.polynomialLength_unary witnessBound
  refine ⟨(fun input => cookLevinWitnessVariables (Fintype.card machine.Q) budget
      (delimit input) (witnessBound.eval input.length)),
    cookLevinWitnessVariables_unary (Fintype.card machine.Q) budget hprefix hwidth,
    (fun input => freeTableauCNF machine.toNTM
      (cookLevinSteps budget (delimit input) (witnessBound.eval input.length))
      (delimit input) (witnessBound.eval input.length)),
    freeTableauCode_mem_FP machine.toNTM budget hprefix hwidth, ?_⟩
  intro input
  exact (freeTableau_count_witnessCount machine budget hmachine input _).trans
    (hcount input).symm

/-- Every machine-defined polynomial witness count has a parsimonious FP map to bounded CNF. -/
theorem sharpP_parsimonious_boundedCNF {f : List Bool → ℕ} (hf : f ∈ RelativizedClasses.SharpP) :
    ∃ query : List Bool → List Bool, query ∈ FP ∧
      ∀ input, boundedCNFCount (query input) = f input := by
  obtain ⟨width, hwidth, formula, hformula, hcount⟩ := sharpP_parsimonious_formula hf
  exact ⟨(fun input => boundedCNFCode (width input) (formula input)),
    mem_FP_pair hwidth.mem_FP hformula,
    fun input => (boundedCNFCount_code (width input) (formula input)).trans (hcount input)⟩

end Permanents
