import SchubertSandwich.RelativizedClasses.TranscriptSimulation
import SchubertSandwich.RelativizedClasses.Padding

/-!
# Polynomial-time preprocessing of oracle programs

A polynomial-time preprocessor changes the input to every query while preserving the answers.
Extra queries beyond the effective polynomial budget are ignored by taking the required prefix.
-/

noncomputable section

namespace RelativizedClasses

open Complexity
open scoped Classical

/-- A shorter transcript is precisely the initial segment of any longer transcript. -/
theorem transcript_take (oracle : Language) (query : List Bool → List Bool) (x : List Bool)
    {short long : ℕ} (h : short ≤ long) :
    (transcript oracle query x long).take short = transcript oracle query x short := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction extra with
  | zero =>
      have hfull : (transcript oracle query x short).take
          (transcript oracle query x short).length = transcript oracle query x short :=
        List.take_length
      simpa only [Nat.add_zero, transcript_length] using hfull
  | succ extra ih =>
      simp only [Nat.add_succ, transcript_succ, List.take_append, transcript_length,
        Nat.sub_eq_zero_of_le (Nat.le_add_right short extra), List.take_zero, List.append_nil, ih]

/-- Feed a polynomial-time transformed input to an oracle program without changing its answers. -/
def preimageQuery (preprocess query : List Bool → List Bool) (state : List Bool) : List Bool :=
  query (pair (preprocess (pairFst state)) (pairSnd state))

/-- Preprocessing the original input produces the same transcript at every query count. -/
theorem transcript_preimageQuery (oracle : Language) (preprocess query : List Bool → List Bool)
    (x : List Bool) (rounds : ℕ) :
    transcript oracle (preimageQuery preprocess query) x rounds =
      transcript oracle query (preprocess x) rounds := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      simp only [transcript_succ, ih, preimageQuery, pairFst_pair, pairSnd_pair]

/-- Relative polynomial-time functions are closed under ordinary polynomial-time preprocessing. -/
theorem FPRel_preimage {oracle : Language} {f preprocess : List Bool → List Bool}
    (hf : f ∈ FPRel oracle) (hpreprocess : preprocess ∈ FP) :
    (fun x => f (preprocess x)) ∈ FPRel oracle := by
  obtain ⟨budget, query, output, hquery, houtput, hcorrect⟩ := hf
  have heffective := polynomial_eval_unary budget (UnaryFn.length hpreprocess)
  obtain ⟨bound, hbound⟩ := unaryFn_polynomial_bound heffective
  have hinput := mem_FP_comp pairFst_mem_FP hpreprocess
  have hquery' : preimageQuery preprocess query ∈ FP :=
    mem_FP_comp (mem_FP_pair hinput pairSnd_mem_FP) hquery
  have hprefix := take_mem_FP pairSnd_mem_FP (heffective.comp pairFst_mem_FP)
  have houtput' := mem_FP_comp (mem_FP_pair hinput hprefix) houtput
  refine ⟨bound, preimageQuery preprocess query,
    (fun state => output (pair (preprocess (pairFst state))
      ((pairSnd state).take (budget.eval (preprocess (pairFst state)).length)))),
    hquery', houtput', ?_⟩
  intro x
  simp only [pairFst_pair, pairSnd_pair, transcript_preimageQuery,
    transcript_take oracle query (preprocess x) (hbound x)]
  exact hcorrect (preprocess x)

/-- Relative polynomial-time languages are closed under ordinary polynomial-time preimages. -/
theorem PRel_preimage {oracle language : Language} {preprocess : List Bool → List Bool}
    (hlanguage : language ∈ PRel oracle) (hpreprocess : preprocess ∈ FP) :
    preprocess ⁻¹' language ∈ PRel oracle := by
  obtain ⟨verdict, hflag, hcorrect⟩ := hlanguage
  exact ⟨(fun x => verdict (preprocess x)), FPRel_preimage hflag hpreprocess,
    fun x => hcorrect (preprocess x)⟩

/-- An ordinary polynomial-time guard can be conjoined with a relative decision language. -/
theorem PRel_and_fpPred {oracle language : Language} {guard : List Bool → Prop}
    (hlanguage : language ∈ PRel oracle) (hguard : FPPred guard) :
    {x | guard x ∧ x ∈ language} ∈ PRel oracle := by
  classical
  obtain ⟨verdict, ⟨budget, query, output, hquery, houtput, hcorrect⟩, hlanguage⟩ := hlanguage
  refine ⟨(fun x => if guard x then verdict x else false), ?_, ?_⟩
  · refine ⟨budget, query, (fun state => if guard (pairFst state) then output state else [false]),
      hquery, FPPred.ite_mem_FP (hguard.comp pairFst_mem_FP) houtput (constFn_mem_FP [false]), ?_⟩
    intro x
    simp only [pairFst_pair]
    by_cases h : guard x
    · simpa only [h, ↓reduceIte] using hcorrect x
    · simp only [h, ↓reduceIte]
  · intro x
    by_cases h : guard x <;> simp only [h, ↓reduceIte, Set.mem_ofPred_eq, true_and,
      false_and, Bool.false_eq_true]
    exact hlanguage x

/-- Relative counting admits shorter computable witness formats with unique zero padding. -/
theorem mem_SharpPRel_of_unary_length {oracle : Language} {f : List Bool → ℕ}
    {length : List Bool → ℕ} (hlength : UnaryFn length) {verifier : Language}
    (hverifier : verifier ∈ PRel oracle)
    (hcount : ∀ x, f x = witnessCount verifier (length x) x) : f ∈ SharpPRel oracle := by
  have hprefix := hlength.comp pairFst_mem_FP
  have htake := take_mem_FP pairSnd_mem_FP hprefix
  have hpreprocess := mem_FP_pair pairFst_mem_FP htake
  have hguard := LinearProgramming.FPPred.eqString (drop_mem_FP pairSnd_mem_FP hprefix)
    (((UnaryFn.length pairSnd_mem_FP).sub hprefix).replicate_mem_FP false)
  have hpadded : zeroPaddedVerifier length verifier ∈ PRel oracle :=
    PRel_and_fpPred (PRel_preimage hverifier hpreprocess) hguard
  obtain ⟨p, hp⟩ := unaryFn_polynomial_bound hlength
  refine ⟨p, zeroPaddedVerifier length verifier, hpadded, fun x => ?_⟩
  rw [hcount x]
  simpa only [Nat.add_sub_of_le (hp x)] using
    witnessCount_zeroPadding verifier length x (p.eval x.length - length x)

end RelativizedClasses
