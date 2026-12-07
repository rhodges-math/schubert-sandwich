import SchubertSandwich.Permanents.BoundedCNFRead
import SchubertSandwich.Permanents.SharpPThreeCNF
import SchubertSandwich.RelativizedClasses.Parity
import SchubertSandwich.RelativizedClasses.Padding
import SchubertSandwich.RelativizedClasses.WitnessCardinality
import Complexitylib.SAT.Headline

/-! # Parity completeness of bounded 3-CNF -/

namespace Permanents

open Complexity Complexity.SAT RelativizedClasses

/-- The bounded 3-CNF wires whose satisfying-assignment count is odd. -/
def oddThreeCNF : Language :=
  {wire | ∃ (width : ℕ) (f : CNF), wire = boundedCNFCode width f ∧
    CNFInWidth width f ∧ CNFThree f ∧ Odd (countCNF width f)}

/-- Every accepted string is a valid bounded width-three formula wire. -/
theorem validThreeCNFCode_of_mem_odd {wire : List Bool} (h : wire ∈ oddThreeCNF) :
    ValidThreeCNFCode wire := by
  obtain ⟨width, f, he, hv, hs, _⟩ := h
  exact ⟨width, f, he, hv, hs⟩

/-- On a bounded width-three formula, language membership is exactly parity of its count. -/
theorem mem_oddThreeCNF_encode (width : ℕ) (f : CNF) (hv : CNFInWidth width f) (hs : CNFThree f) :
    boundedCNFCode width f ∈ oddThreeCNF ↔ Odd (countCNF width f) := by
  constructor
  · rintro ⟨m, g, he, _, _, hodd⟩
    obtain ⟨rfl, rfl⟩ := boundedCNFCode_inj he
    exact hodd
  · intro h
    exact ⟨width, f, rfl, hv, hs, h⟩

/-- Odd bounded 3-CNF is the parity language of the zero-extended satisfying assignment count. -/
theorem mem_oddThreeCNF_iff_threeCNFCount (wire : List Bool) :
    wire ∈ oddThreeCNF ↔ Odd (threeCNFCount wire) := by
  by_cases h : ValidThreeCNFCode wire
  · obtain ⟨n, f, rfl, hv, hs⟩ := h
    rw [threeCNFCount_code n f hv hs, mem_oddThreeCNF_encode n f hv hs]
  · simp [threeCNFCount_of_invalid h, mt validThreeCNFCode_of_mem_odd h]

/-- The parsimonious polynomial witness-count reduction makes odd 3-CNF parity-hard. -/
theorem oddThreeCNF_parityHard : ParityPHard oddThreeCNF := by
  intro source hsource
  obtain ⟨f, hf, hodd⟩ := hsource
  obtain ⟨write, hwrite, hformula⟩ := sharpP_parsimonious_threeCNF hf
  refine ⟨⟨write, hwrite, fun input => ?_⟩⟩
  obtain ⟨width, formula, he, hv, hs, hcount⟩ := hformula input
  rw [he, mem_oddThreeCNF_encode width formula hv hs, hcount]
  exact hodd input

/-- A valid 3-CNF wire paired with an assignment whose truncation passes the SAT verifier. -/
private def threeCNFAssignmentVerifier : Language :=
  {y | ValidThreeCNFCode (pairFst y) ∧
    pair (pairSnd (pairFst y)) ((pairSnd y).take ((pairSnd (pairFst y)).length + 1)) ∈
      pairLang SAT.Witness}

/-- The 3-CNF assignment verifier is decidable in polynomial time. -/
private theorem threeCNFAssignmentVerifier_mem_P : threeCNFAssignmentVerifier ∈ P := by
  have hformula : (fun y => pairSnd (pairFst y)) ∈ FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hbound : UnaryFn (fun y => (pairSnd (pairFst y)).length + 1) :=
    (UnaryFn.length hformula).add (UnaryFn.const 1)
  have hsat := (fpPred_of_mem_P pairLang_witness_mem_P).comp
    (mem_FP_pair hformula (take_mem_FP pairSnd_mem_FP hbound))
  exact mem_P_of_fpPred
    (((validThreeCNFCode_fpPred.comp pairFst_mem_FP).and hsat).of_iff fun _ => Iff.rfl)

/-- On a canonical 3-CNF wire the verifier accepts exactly the satisfying assignments. -/
private theorem mem_threeCNFAssignmentVerifier (width : ℕ) (f : CNF) (hv : CNFInWidth width f)
    (hs : CNFThree f) (assignment : List Bool) :
    pair (boundedCNFCode width f) assignment ∈ threeCNFAssignmentVerifier ↔
      CNF.eval assignment f = true := by
  have hsnd : pairSnd (boundedCNFCode width f) = f.encode := pairSnd_pair _ _
  have hbound := CNF.maxVar_le_encode_length f
  simp only [threeCNFAssignmentVerifier, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair, hsnd,
    mem_pairLang_pair]
  constructor
  · rintro ⟨_, φ, hφ, _, heval⟩
    have hf := congrArg CNF.decode? hφ
    simp only [CNF.decode?_encode, Option.some.injEq] at hf
    subst hf
    rwa [CNF.eval_take _ _ _ (by omega)] at heval
  · intro heval
    refine ⟨⟨width, f, rfl, hv, hs⟩, f, rfl, List.length_take_le _ _, ?_⟩
    rwa [CNF.eval_take _ _ _ (by omega)]

open scoped Classical in
/-- The zero-extended 3-CNF count counts accepted assignments of the declared width. -/
private theorem threeCNFCount_eq_witnessCount (wire : List Bool) :
    threeCNFCount wire = witnessCount threeCNFAssignmentVerifier (pairFst wire).length wire := by
  by_cases h : ValidThreeCNFCode wire
  · obtain ⟨width, f, rfl, hv, hs⟩ := h
    have hwidth : (pairFst (boundedCNFCode width f)).length = width := by
      simp only [boundedCNFCode, pairFst_pair, List.length_replicate]
    rw [threeCNFCount_code width f hv hs, hwidth, witnessCount_eq_natCard, countCNF,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun bits =>
      (mem_threeCNFAssignmentVerifier width f hv hs (List.ofFn bits)).symm)
  · rw [threeCNFCount_of_invalid h]
    symm
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro bits _ hmem
    simp only [threeCNFAssignmentVerifier, Set.mem_ofPred_eq, pairFst_pair] at hmem
    exact h hmem.1

/-- The zero-extended 3-CNF satisfying-assignment count is in `SharpP`. -/
theorem threeCNFCount_mem_SharpP : threeCNFCount ∈ SharpP :=
  mem_SharpP_of_unary_length (UnaryFn.length pairFst_mem_FP) threeCNFAssignmentVerifier_mem_P
    threeCNFCount_eq_witnessCount

/-- Counting 3-CNF satisfying assignments is `SharpP`-complete under parsimonious FP maps. -/
theorem threeCNFCount_parsimoniousComplete :
    threeCNFCount ∈ SharpP ∧ ∀ f ∈ SharpP, ∃ write : List Bool → List Bool, write ∈ FP ∧
      ∀ input, ValidThreeCNFCode (write input) ∧ threeCNFCount (write input) = f input := by
  refine ⟨threeCNFCount_mem_SharpP, fun f hf => ?_⟩
  obtain ⟨write, hwrite, hformula⟩ := sharpP_parsimonious_threeCNF hf
  refine ⟨write, hwrite, fun input => ?_⟩
  obtain ⟨width, formula, he, hv, hs, hcount⟩ := hformula input
  rw [he, threeCNFCount_code width formula hv hs]
  exact ⟨⟨width, formula, rfl, hv, hs⟩, hcount⟩

/-- Odd 3-CNF is the parity language of the `SharpP` function `threeCNFCount`. -/
theorem oddThreeCNF_mem_ParityP : oddThreeCNF ∈ ParityP :=
  ⟨threeCNFCount, threeCNFCount_mem_SharpP, mem_oddThreeCNF_iff_threeCNFCount⟩

/-- Odd 3-CNF is `ParityP`-complete under polynomial-time many-one reductions. -/
theorem oddThreeCNF_parityComplete : ParityPComplete oddThreeCNF :=
  ⟨oddThreeCNF_mem_ParityP, oddThreeCNF_parityHard⟩

end Permanents
