import SchubertSandwich.RangeAvoidance.UniformReverseShape
import SchubertSandwich.RangeAvoidance.UniformTransitionFP
import SchubertSandwich.RangeAvoidance.UniformOrder
import SchubertSandwich.RangeAvoidance.RefutationCode

/-!
# Uniform polynomial-time reverse refutations

Refuting a record uses a bounded stage and one candidate state. Shape, transition compatibility,
lexicographic leastness, and failure compatibility are all deterministic polynomial-time checks.
-/

namespace RangeAvoidance

open Complexity

/-- A local reverse-record refutation is a uniform polynomial-time predicate. -/
theorem reverseRefutes_fpPred {C input padding state bits code candidate : List Bool → List Bool}
    {m : List Bool → ℕ} {stage : List Bool → ℕ}
    (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP) (hpadding : padding ∈ FP)
    (hstate : state ∈ FP) (hbits : bits ∈ FP) (hcode : code ∈ FP)
    (hcandidate : candidate ∈ FP) (hstage : UnaryFn stage)
    (hpaddingLength : ∀ z, (padding z).length = m (input z))
    (hstateLength : ∀ z, (state z).length = m (input z))
    (hbitsLength : ∀ z, (bits z).length = m (input z))
    (hcandidateLength : ∀ z, (candidate z).length = m (input z)) :
    FPPred fun z => ReverseRefutes (uniformTransition C m (input z))
      (⟨padding z, hpaddingLength z⟩ : List.Vector Bool (m (input z)))
      ⟨state z, hstateLength z⟩ (bits z) (decodeReverseRecord (m (input z)) (code z))
      (stage z) ⟨candidate z, hcandidateLength z⟩ := by
  let pad z : List.Vector Bool (m (input z)) := ⟨padding z, hpaddingLength z⟩
  let read z i := (decodeReverseRecord (m (input z)) (code z)).states.getD i (pad z)
  have hwidth := hm.comp hinput
  have hstop := decodeStop_unary hwidth hcode
  have hread : ∀ {index : List Bool → ℕ}, UnaryFn index →
      (fun z => (read z (index z)).val) ∈ FP := by
    intro index hindex
    exact reverseRecord_state_mem_FP hwidth hpadding hcode hindex hpaddingLength
  have hcurrent := hread hstage
  have hnext := hread (hstage.add (UnaryFn.const 1))
  have hfailure := hread hstop
  have hshape := reverseRecordShape_fpPred hwidth hpadding hstate hcode
    hpaddingLength hstateLength hbitsLength
  have hstep : FPPred fun z => uniformTransition C m (input z) (read z (stage z + 1)) =
      (read z (stage z), (bits z).getD (stage z) false) := by
    convert uniformTransition_eq_fpPred hC hm hinput hnext hcurrent
      (getBit_mem_FP hbits hstage) (fun z => List.Vector.toList_length _)
      (fun z => List.Vector.toList_length _) using 1
    rfl
  have hcompatible : FPPred fun z => uniformTransition C m (input z)
      ⟨candidate z, hcandidateLength z⟩ =
        (read z (stage z), (bits z).getD (stage z) false) := by
    convert uniformTransition_eq_fpPred hC hm hinput hcandidate hcurrent
      (getBit_mem_FP hbits hstage) hcandidateLength
      (fun z => List.Vector.toList_length _) using 1
    rfl
  have hfinal : FPPred fun z => uniformTransition C m (input z)
      ⟨candidate z, hcandidateLength z⟩ =
        (read z (decodeStop (m (input z)) (code z)),
          (bits z).getD (decodeStop (m (input z)) (code z)) false) := by
    convert uniformTransition_eq_fpPred hC hm hinput hcandidate hfailure
      (getBit_mem_FP hbits hstop) hcandidateLength
      (fun z => List.Vector.toList_length _) using 1
    rfl
  have hless : FPPred fun z => (⟨candidate z, hcandidateLength z⟩ :
      List.Vector Bool (m (input z))) < read z (stage z + 1) := by
    apply (sameLength_lex_fpPred hcandidate hnext (fun z =>
      (hcandidateLength z).trans (List.Vector.toList_length _).symm)).of_iff
    intro z
    change (candidate z < (read z (stage z + 1)).val) ↔
      (candidate z < (read z (stage z + 1)).val)
    rfl
  have hbefore := FPPred.lt hstage hstop
  exact hshape.not.or ((hbefore.and hstep.not).or
    ((hbefore.and (hless.and hcompatible)).or hfinal))

/-- Adding canonical-format rejection preserves uniform polynomial-time refutation checking. -/
theorem encodedReverseRefutes_fpPred
    {C input padding state bits code candidate : List Bool → List Bool}
    {m : List Bool → ℕ} {stage : List Bool → ℕ}
    (hC : C ∈ FP) (hm : UnaryFn m) (hinput : input ∈ FP) (hpadding : padding ∈ FP)
    (hstate : state ∈ FP) (hbits : bits ∈ FP) (hcode : code ∈ FP)
    (hcandidate : candidate ∈ FP) (hstage : UnaryFn stage)
    (hpaddingLength : ∀ z, (padding z).length = m (input z))
    (hstateLength : ∀ z, (state z).length = m (input z))
    (hbitsLength : ∀ z, (bits z).length = m (input z))
    (hcandidateLength : ∀ z, (candidate z).length = m (input z)) :
    FPPred fun z => EncodedReverseRefutes (uniformTransition C m (input z))
      (⟨padding z, hpaddingLength z⟩ : List.Vector Bool (m (input z)))
      ⟨state z, hstateLength z⟩ ⟨bits z, hbitsLength z⟩ (code z)
      (stage z) ⟨candidate z, hcandidateLength z⟩ :=
  (canonicalReverseCode_fpPred (hm.comp hinput) hcode).not.or
    (reverseRefutes_fpPred hC hm hinput hpadding hstate hbits hcode hcandidate hstage
      hpaddingLength hstateLength hbitsLength hcandidateLength)

end RangeAvoidance
