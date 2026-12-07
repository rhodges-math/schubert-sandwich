import SchubertSandwich.RelativizedClasses.MetricComposition
import SchubertSandwich.RelativizedClasses.Turing
import SchubertSandwich.RelativizedClasses.ShortOutputs
import SchubertSandwich.RelativizedClasses.Lengths

/-! # A metric reduction makes one polynomial-time oracle query

For a target with polynomial binary output length, the metric programs give an adaptive program
with constant query budget one. Machine-defined counting functions satisfy the output hypothesis.
-/

namespace RelativizedClasses

open Complexity Encodings

/-- A metric reduction to a polynomial-output target is an oracle reduction with one call. -/
noncomputable def MetricReduction.toTuring {f g : List Bool → ℕ} (r : MetricReduction f g)
    (hg : PolynomialCountOutput g) : TuringReduction f g := by
  let answerPolynomial := Classical.choose hg
  have hanswer := Classical.choose_spec hg
  let queryExists := unaryFn_polynomial_bound (UnaryFn.length r.query_mem_FP)
  let queryBound := Classical.choose queryExists
  have hqueryBound := Classical.choose_spec queryExists
  let answerExists := unaryFn_polynomial_bound
    (polynomial_eval_unary answerPolynomial (UnaryFn.length r.query_mem_FP))
  let answerBound := Classical.choose answerExists
  have hanswerBound := Classical.choose_spec answerExists
  refine {
    rounds := 1
    query := r.query ∘ pairFst
    finish := fun wire => r.finish (pair (pairFst wire) (bitstringListAt (pairSnd wire) 0))
    query_mem_FP := mem_FP_comp pairFst_mem_FP r.query_mem_FP
    finish_mem_FP := mem_FP_comp (mem_FP_pair pairFst_mem_FP
      (bitstringListAt_mem_FP pairSnd_mem_FP (UnaryFn.const 0))) r.finish_mem_FP
    queryBound := queryBound
    answerBound := answerBound
    query_length := ?_
    answer_length := ?_
    correct := ?_ }
  · intro x i hi
    have heq : i = 0 := by simpa only [Polynomial.eval_one, Nat.lt_one_iff] using hi
    subst i
    simpa only [Function.comp_apply, pairFst_pair] using hqueryBound x
  · intro x i hi
    have heq : i = 0 := by simpa only [Polynomial.eval_one, Nat.lt_one_iff] using hi
    subst i
    simpa only [Function.comp_apply, pairFst_pair] using
      (hanswer (r.query x)).trans (hanswerBound x)
  · intro x
    simp only [Polynomial.eval_one, countTranscript, List.nil_append,
      Function.comp_apply, pairFst_pair, pairSnd_pair, bitstringListAt, bitstringListCode,
      Function.iterate_zero_apply, bitstringListBody, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    exact r.correct x

/-- A metric reduction is a polynomial-time Turing reduction for targets
with short binary outputs. -/
theorem MetricReduces.toTuring {f g : List Bool → ℕ} (r : f ≤ₘ g)
    (hg : PolynomialCountOutput g) : f ≤ₜ g := by
  obtain ⟨r⟩ := r
  exact ⟨r.toTuring hg⟩

/-- Metric counting hardness implies Turing counting hardness for a polynomial-output target. -/
theorem MetricSharpPHard.turingHard {g : List Bool → ℕ}
    (h : MetricSharpPHard g) (hg : PolynomialCountOutput g) : TuringSharpPHard g :=
  fun f hf => (h f hf).toTuring hg

end RelativizedClasses
