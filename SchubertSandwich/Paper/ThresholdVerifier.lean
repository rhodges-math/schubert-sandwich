import SchubertSandwich.Paper.ThresholdCertificate
import SchubertSandwich.RangeAvoidance.UniformOrder
import SchubertSandwich.RelativizedClasses.Lengths

/-! # Polynomial-time verification of ordered lower witnesses

The certificate's unary count is compared with the input's canonical binary threshold.
Its witnesses share one seed and have the same width. Pairwise lexicographic comparisons
exclude repetitions, while lower acceptance certifies each counted witness.
-/

namespace Sandwich

open Complexity Encodings LinearProgramming RelativizedClasses RangeAvoidance

/-- A seed and a polynomially bounded strictly ordered list of accepted lower witnesses. -/
def thresholdVerifier (bound : Polynomial ℕ) : Language :=
  {code |
    thresholdCode (thresholdTriple (pairFst code)) (thresholdCertificateCount code) =
      pairFst code ∧
    0 < thresholdCertificateCount code ∧
    thresholdCertificateCount code ≤ bound.eval (pairFst code).length ∧
    (thresholdCertificateSeed code).length = rawSeedLength (thresholdPrepared code) ∧
    (thresholdCertificateBody code).length =
      thresholdCertificateCount code * rawWitnessLength (thresholdPrepared code) ∧
    (∀ i < thresholdCertificateCount code,
      rawLower (verifierCode (thresholdPrepared code) (thresholdCertificateSeed code)
        (thresholdCertificateWitness code i)) = true) ∧
    ∀ i < thresholdCertificateCount code, ∀ j < thresholdCertificateCount code,
      i < j → thresholdCertificateWitness code i < thresholdCertificateWitness code j}

private theorem thresholdWitnessesAccepted_fpPred : FPPred fun code =>
    ∀ i < thresholdCertificateCount code,
      rawLower (verifierCode (thresholdPrepared code) (thresholdCertificateSeed code)
        (thresholdCertificateWitness code i)) = true := by
  have hcall := mem_FP_pair
    (mem_FP_comp pairFst_mem_FP thresholdPrepared_mem_FP)
    (mem_FP_pair (mem_FP_comp pairFst_mem_FP thresholdCertificateSeed_mem_FP)
      (thresholdCertificateWitness_mem_FP pairFst_mem_FP UnaryFn.index))
  have hflag := FPPred.of_flag (mem_FP_comp
    (g := fun z => [rawLower z]) hcall rawLower_mem_FP)
  apply (FPPred.forall_lt thresholdCertificateCount_unary hflag).of_iff
  intro code
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate,
    verifierCode]

private theorem thresholdWitnessesOrdered_fpPred : FPPred fun code =>
    ∀ i < thresholdCertificateCount code, ∀ j < thresholdCertificateCount code,
      i < j → thresholdCertificateWitness code i < thresholdCertificateWitness code j := by
  let base : List Bool → List Bool := fun q => pairFst (pairFst q)
  let first : List Bool → ℕ := fun q => (pairSnd (pairFst q)).length
  let second : List Bool → ℕ := fun q => (pairSnd q).length
  have hbase : base ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hfirst : UnaryFn first := UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  have hsecond : UnaryFn second := UnaryFn.index
  have hless := sameLength_lex_fpPred
    (thresholdCertificateWitness_mem_FP hbase hfirst)
    (thresholdCertificateWitness_mem_FP hbase hsecond) (fun q => by
      rw [length_thresholdCertificateWitness, length_thresholdCertificateWitness])
  have hcomparison : FPPred fun code => first code < second code →
        thresholdCertificateWitness (base code) (first code) <
          thresholdCertificateWitness (base code) (second code) :=
    ((FPPred.lt hfirst hsecond).not.or hless).of_iff (fun _ => by tauto)
  have hordered := FPPred.forall_lt thresholdCertificateCount_unary
    (FPPred.forall_lt (thresholdCertificateCount_unary.comp pairFst_mem_FP)
      hcomparison)
  apply hordered.of_iff
  intro code
  simp only [base, first, second, pairFst_pair, pairSnd_pair,
    List.length_replicate]

/-- A threshold certificate is checked in deterministic polynomial time. -/
theorem thresholdVerifier_mem_P (bound : Polynomial ℕ) : thresholdVerifier bound ∈ P := by
  have hinput := mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    thresholdCertificateCount_bits_mem_FP
  have hcode := FPPred.eqString hinput pairFst_mem_FP
  have hpositive := FPPred.lt (UnaryFn.const 0) thresholdCertificateCount_unary
  have hbound := FPPred.le thresholdCertificateCount_unary
    ((polynomialLength_unary bound).comp pairFst_mem_FP)
  have hseed := FPPred.eq (UnaryFn.length thresholdCertificateSeed_mem_FP)
    (rawSeedLength_unary.comp thresholdPrepared_mem_FP)
  have hbody := FPPred.eq (UnaryFn.length thresholdCertificateBody_mem_FP)
    (thresholdCertificateCount_unary.mul (rawWitnessLength_unary.comp thresholdPrepared_mem_FP))
  exact mem_P_of_fpPred (hcode.and (hpositive.and (hbound.and
    (hseed.and (hbody.and
      (thresholdWitnessesAccepted_fpPred.and thresholdWitnessesOrdered_fpPred))))))

end Sandwich
