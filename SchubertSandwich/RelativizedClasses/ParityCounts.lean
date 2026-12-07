import SchubertSandwich.RelativizedClasses.Parity
import SchubertSandwich.RelativizedClasses.Padding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Ring.Int.Parity

/-! # Counting closure for parity languages

A tag bit makes two padded witness families disjoint, so their counts add. Consequently the
parity of a GapP difference is the parity of a polynomial witness count.
-/

noncomputable section

namespace RelativizedClasses

open Complexity LinearProgramming
open scoped Classical BigOperators

/-- Expand a witness count as a sum of its Boolean acceptance indicators. -/
theorem witnessCount_eq_sum (verifier : Language) (length : ℕ) (input : List Bool) :
    witnessCount verifier length input =
      ∑ witness : Fin length → Bool,
        if pair input (List.ofFn witness) ∈ verifier then 1 else 0 := by
  simp only [witnessCount, Finset.sum_boole, Nat.cast_id]

/-- A first witness bit selects one of two verifiers, both reading the remaining bits. -/
def taggedCountVerifier (left right : Language) : Language :=
  {wire | if ((pairSnd wire)[0]?).getD false then
      pair (pairFst wire) ((pairSnd wire).drop 1) ∈ right
    else pair (pairFst wire) ((pairSnd wire).drop 1) ∈ left}

/-- The tag splits the length-(n+1) witness family into the two length-n families. -/
theorem witnessCount_tagged (left right : Language) (length : ℕ) (input : List Bool) :
    witnessCount (taggedCountVerifier left right) (length + 1) input =
      witnessCount left length input + witnessCount right length input := by
  rw [witnessCount_eq_sum]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (length + 1) => Bool))]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  change (∑ witness : Fin length → Bool,
      if pair input (List.ofFn (Fin.cons true witness)) ∈ taggedCountVerifier left right then
        1 else 0) + (∑ witness : Fin length → Bool,
      if pair input (List.ofFn (Fin.cons false witness)) ∈ taggedCountVerifier left right then
        1 else 0) = _
  simp only [List.ofFn_cons, taggedCountVerifier, Set.mem_ofPred_eq, pairFst_pair,
    pairSnd_pair, List.getElem?_cons_zero, Option.getD_some,
    Bool.false_eq_true, ↓reduceIte, List.drop_succ_cons, List.drop_zero]
  rw [← witnessCount_eq_sum, ← witnessCount_eq_sum, Nat.add_comm]

/-- A tag and a polynomial-time branch test preserve deterministic polynomial time. -/
theorem taggedCountVerifier_mem_P {left right : Language} (hleft : left ∈ P) (hright : right ∈ P) :
    taggedCountVerifier left right ∈ P := by
  obtain ⟨leftFlag, hleftFlag, hleftCorrect⟩ := fpPred_of_mem_P hleft
  obtain ⟨rightFlag, hrightFlag, hrightCorrect⟩ := fpPred_of_mem_P hright
  let tailInput := fun wire => pair (pairFst wire) ((pairSnd wire).drop 1)
  have htail : tailInput ∈ FP :=
    mem_FP_pair pairFst_mem_FP (drop_mem_FP pairSnd_mem_FP (UnaryFn.const 1))
  have htag := FPPred.getBit pairSnd_mem_FP (UnaryFn.const 0)
  let verdict := fun wire => if ((pairSnd wire)[0]?).getD false then
    rightFlag (tailInput wire) else leftFlag (tailInput wire)
  refine mem_P_of_fpPred ⟨verdict, ?_, ?_⟩
  · refine mem_FP_of_eq (FPPred.ite_mem_FP htag
      (mem_FP_comp htail hrightFlag) (mem_FP_comp htail hleftFlag)) ?_
    intro wire
    simp only [verdict]
    cases ((pairSnd wire)[0]?).getD false <;> rfl
  · intro wire
    change (if ((pairSnd wire)[0]?).getD false then
      pair (pairFst wire) ((pairSnd wire).drop 1) ∈ right else
      pair (pairFst wire) ((pairSnd wire).drop 1) ∈ left) ↔ verdict wire = true
    cases hbit : ((pairSnd wire)[0]?).getD false
    · simp only [verdict, hbit, Bool.false_eq_true, ↓reduceIte]
      convert hleftCorrect (tailInput wire) using 1; rfl
    · simp only [verdict, hbit, ↓reduceIte]
      convert hrightCorrect (tailInput wire) using 1; rfl

/-- The sum of two machine-defined polynomial witness counts is another such count. -/
theorem SharpP_add {left right : List Bool → ℕ} (hleft : left ∈ SharpP) (hright : right ∈ SharpP) :
    (fun input => left input + right input) ∈ SharpP := by
  obtain ⟨p, leftVerifier, hleftP, hleftCount⟩ := hleft
  obtain ⟨q, rightVerifier, hrightP, hrightCount⟩ := hright
  let leftLength := fun input : List Bool => p.eval input.length
  let rightLength := fun input : List Bool => q.eval input.length
  have hL : UnaryFn leftLength := polynomialLength_unary p
  have hR : UnaryFn rightLength := polynomialLength_unary q
  let leftPadded := zeroPaddedVerifier leftLength leftVerifier
  let rightPadded := zeroPaddedVerifier rightLength rightVerifier
  refine mem_SharpP_of_unary_length ((hL.add hR).add (UnaryFn.const 1))
    (taggedCountVerifier_mem_P (zeroPaddedVerifier_mem_P hL hleftP)
      (zeroPaddedVerifier_mem_P hR hrightP)) ?_
  intro input
  rw [witnessCount_tagged]
  have hl := witnessCount_zeroPadding leftVerifier leftLength input (rightLength input)
  have hr := witnessCount_zeroPadding rightVerifier rightLength input (leftLength input)
  change left input + right input =
    witnessCount leftPadded (leftLength input + rightLength input) input +
      witnessCount rightPadded (leftLength input + rightLength input) input
  rw [← hl, Nat.add_comm (leftLength input) (rightLength input), ← hr]
  exact congrArg₂ Nat.add (hleftCount input) (hrightCount input)

/-- The parity of a GapP difference is recognized by the sum of its two witness counts. -/
theorem mem_ParityP_of_GapP {f : List Bool → ℤ} (hf : f ∈ GapP) :
    {input | Odd (f input)} ∈ ParityP := by
  obtain ⟨positive, negative, hpositive, hnegative, hcount⟩ := hf
  refine ⟨(fun input => positive input + negative input), SharpP_add hpositive hnegative, ?_⟩
  intro input
  change Odd (f input) ↔ Odd (positive input + negative input)
  rw [hcount, Int.odd_sub, ← Int.odd_add, ← Nat.cast_add, Int.odd_coe_nat]

/-- Polynomial witness counts remain polynomial witness counts after an FP input map. -/
theorem SharpP_preimage {count : List Bool → ℕ} (hcount : count ∈ SharpP)
    {preprocess : List Bool → List Bool} (hpreprocess : preprocess ∈ FP) :
    (fun input => count (preprocess input)) ∈ SharpP := by
  obtain ⟨p, verifier, hverifier, hvalue⟩ := hcount
  let changed : Language := {wire | pair (preprocess (pairFst wire)) (pairSnd wire) ∈ verifier}
  have hchanged : changed ∈ P := mem_P_of_fpPred
    (((fpPred_of_mem_P hverifier).comp
      (mem_FP_pair (mem_FP_comp pairFst_mem_FP hpreprocess) pairSnd_mem_FP)).of_iff
        (fun _ => Iff.rfl))
  refine mem_SharpP_of_unary_length
    (polynomial_eval_unary p (UnaryFn.length hpreprocess)) hchanged ?_
  intro input
  rw [hvalue]
  unfold witnessCount
  congr 1
  ext witness
  simp only [Finset.mem_filter, changed, Set.mem_ofPred_eq, pairFst_pair, pairSnd_pair]

/-- Restricting a parity language to a deterministic polynomial-time domain preserves membership. -/
theorem ParityP_inter_P {language domain : Language}
    (hlanguage : language ∈ ParityP) (hdomain : domain ∈ P) : domain ∩ language ∈ ParityP := by
  obtain ⟨count, ⟨p, verify, hverify, hcount⟩, hodd⟩ := hlanguage
  let checked : Language := {wire | pairFst wire ∈ domain ∧ wire ∈ verify}
  have hchecked : checked ∈ P := mem_P_of_fpPred
    ((((fpPred_of_mem_P hdomain).comp pairFst_mem_FP).and (fpPred_of_mem_P hverify)).of_iff
      (fun _ => Iff.rfl))
  refine ⟨(fun x => witnessCount checked (p.eval x.length) x),
    ⟨p, checked, hchecked, fun _ => rfl⟩, fun input => ?_⟩
  change (input ∈ domain ∧ input ∈ language) ↔
    Odd (witnessCount checked (p.eval input.length) input)
  by_cases h : input ∈ domain
  · rw [hodd, hcount]
    simp [witnessCount, checked, pairFst_pair, h]
  · simp [witnessCount, checked, pairFst_pair, h]

end RelativizedClasses
