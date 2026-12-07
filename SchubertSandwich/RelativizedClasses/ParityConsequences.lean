import SchubertSandwich.RelativizedClasses.ParityCounts

/-! # Consequences of parity completeness

Deterministic decision is a special case of parity counting. A parity-hard count therefore
cannot have a parsimonious FP map to an integer count with parity in P unless the two classes agree.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- Ignoring the witness gives all binary strings or none, according to the input language. -/
theorem witnessCount_inputOnly (language : Language) (length : ℕ) (input : List Bool) :
    witnessCount {wire | pairFst wire ∈ language} length input =
      if input ∈ language then 2 ^ length else 0 := by
  by_cases h : input ∈ language <;> simp [witnessCount, pairFst_pair, h]

/-- A deterministic language has a zero-bit witness count equal to its characteristic function. -/
theorem P_subset_ParityP : P ⊆ ParityP := by
  intro language hlanguage
  have hverify : {wire | pairFst wire ∈ language} ∈ P := mem_P_of_fpPred
    (((fpPred_of_mem_P hlanguage).comp pairFst_mem_FP).of_iff fun _ => Iff.rfl)
  refine ⟨(fun input => if input ∈ language then 1 else 0),
    mem_SharpP_of_unary_length (UnaryFn.const 0) hverify (fun input => ?_), ?_⟩
  · rw [witnessCount_inputOnly]
    simp only [pow_zero]
  · intro input
    by_cases h : input ∈ language <;> simp [h]

/-- If a parity-hard language is decidable in P, every parity language is decidable in P. -/
theorem ParityPHard.collapse {language : Language} (hhard : ParityPHard language)
    (hlanguage : language ∈ P) : P = ParityP := by
  apply Set.Subset.antisymm P_subset_ParityP
  intro source hsource
  obtain ⟨reduction⟩ := hhard source hsource
  exact reduction.mem_P hlanguage

/-- A parsimonious map preserves parity, including when the target count can be negative. -/
def oddReductionOfParsimonious {source : List Bool → ℕ} {target : List Bool → ℤ}
    (query : List Bool → List Bool) (hquery : query ∈ FP)
    (hcount : ∀ input, target (query input) = (source input : ℤ)) :
    ManyOneReduction {input | Odd (source input)} {input | Odd (target input)} where
  query := query
  query_mem_FP := hquery
  correct input := by
    change Odd (source input) ↔ Odd (target (query input))
    rw [hcount, Int.odd_coe_nat]

end RelativizedClasses
