import SchubertSandwich.RelativizedClasses.OneQuery
import SchubertSandwich.RelativizedClasses.Padding

/-! # Padding one-query witness formats

Trimming the verifier input and checking its zero suffix adds only polynomial-time work.
The single query is still made on the trimmed input.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- Checking zero padding preserves the single-query bound of a verifier. -/
theorem zeroPaddedVerifier_mem_PRelOneQuery {length : List Bool → ℕ} (hlength : UnaryFn length)
    {oracle verifier : Language} (hverifier : verifier ∈ PRelOneQuery oracle) :
    zeroPaddedVerifier length verifier ∈ PRelOneQuery oracle := by
  obtain ⟨query, hquery, verdict, hverdict, hcorrect⟩ := hverifier
  let short := fun z : List Bool =>
    pair (pairFst z) ((pairSnd z).take (length (pairFst z)))
  have hprefix := hlength.comp pairFst_mem_FP
  have hshort : short ∈ FP :=
    mem_FP_pair pairFst_mem_FP (take_mem_FP pairSnd_mem_FP hprefix)
  have hdrop := drop_mem_FP pairSnd_mem_FP hprefix
  have hzeros := ((UnaryFn.length pairSnd_mem_FP).sub hprefix).replicate_mem_FP false
  have hsuffix := (LinearProgramming.FPPred.eqString hdrop hzeros).comp pairFst_mem_FP
  have hdata := mem_FP_pair (mem_FP_comp pairFst_mem_FP hshort) pairSnd_mem_FP
  have haccept : FPPred fun state =>
      verdict (pair (short (pairFst state)) (pairSnd state)) = true := by
    refine ⟨fun state => verdict (pair (short (pairFst state)) (pairSnd state)),
      ?_, fun _ => Iff.rfl⟩
    exact mem_FP_comp hdata hverdict
  obtain ⟨flag, hflag, htest⟩ := hsuffix.and haccept
  refine ⟨query ∘ short, mem_FP_comp hshort hquery, flag, hflag, fun x => ?_⟩
  simp only [Function.comp_apply]
  rw [← htest]
  simp only [pairFst_pair, pairSnd_pair]
  change (_ ∧ short x ∈ verifier) ↔ _
  rw [hcorrect]

/-- A polynomial-time computable witness length suffices for a one-query count. -/
theorem mem_SharpPRelOneQuery_of_unary_length {f : List Bool → ℕ} {length : List Bool → ℕ}
    (hlength : UnaryFn length) {oracle verifier : Language}
    (hverifier : verifier ∈ PRelOneQuery oracle)
    (hcount : ∀ x, f x = witnessCount verifier (length x) x) : f ∈ SharpPRelOneQuery oracle := by
  obtain ⟨p, hp⟩ := unaryFn_polynomial_bound hlength
  refine ⟨p, zeroPaddedVerifier length verifier,
    zeroPaddedVerifier_mem_PRelOneQuery hlength hverifier, fun x => ?_⟩
  rw [hcount x]
  simpa only [Nat.add_sub_of_le (hp x)] using
    witnessCount_zeroPadding verifier length x (p.eval x.length - length x)

end RelativizedClasses
