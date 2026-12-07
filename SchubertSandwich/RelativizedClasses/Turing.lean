import SchubertSandwich.RelativizedClasses.Metric
import SchubertSandwich.Encodings.BitstringLists

/-! # Polynomial-time adaptive reductions of counting functions

Each query is an FP function of the original input and the preceding binary answers. A polynomial
query budget and polynomial query and answer lengths bound the complete oracle computation.
-/

namespace RelativizedClasses

open Complexity Encodings

/-- The chronological binary answers to an adaptive sequence of function-oracle queries. -/
def countTranscript (oracle : List Bool → ℕ) (query : List Bool → List Bool)
    (input : List Bool) : ℕ → List (List Bool)
  | 0 => []
  | rounds + 1 =>
      let answers := countTranscript oracle query input rounds
      answers ++ [binaryCountCode (oracle (query (pair input (bitstringListCode answers))))]

/-- Uniform polynomial-time oracle programs with polynomially bounded queries and binary answers. -/
structure TuringReduction (f g : List Bool → ℕ) where
  /-- A polynomial bound on the number of adaptive oracle calls. -/
  rounds : Polynomial ℕ
  /-- The next query, given the original input and the encoded answer history. -/
  query : List Bool → List Bool
  /-- The output program on the original input and the encoded complete answer history. -/
  finish : List Bool → List Bool
  /-- Each next query is computed in polynomial time in its input state. -/
  query_mem_FP : query ∈ FP
  /-- The output computation is polynomial-time. -/
  finish_mem_FP : finish ∈ FP
  /-- A polynomial bound on every query length as a function of original input length. -/
  queryBound : Polynomial ℕ
  /-- A polynomial bound on every binary answer length as a function of original input length. -/
  answerBound : Polynomial ℕ
  /-- The query bound holds throughout the oracle computation. -/
  query_length : ∀ x i, i < rounds.eval x.length →
    (query (pair x (bitstringListCode (countTranscript g query x i)))).length ≤
      queryBound.eval x.length
  /-- The answer bound holds throughout the oracle computation. -/
  answer_length : ∀ x i, i < rounds.eval x.length →
    (binaryCountCode (g (query (pair x
      (bitstringListCode (countTranscript g query x i)))))).length ≤ answerBound.eval x.length
  /-- The oracle transcript determines the canonical binary output count. -/
  correct : ∀ x, finish (pair x
    (bitstringListCode (countTranscript g query x (rounds.eval x.length)))) = binaryCountCode (f x)

/-- Polynomial-time adaptive reducibility of natural-valued functions. -/
def TuringReduces (f g : List Bool → ℕ) : Prop := Nonempty (TuringReduction f g)

/-- Notation for polynomial-time Turing reducibility. -/
scoped infix:50 " ≤ₜ " => TuringReduces

/-- Every machine-defined polynomial witness count is polynomial-time Turing
reducible to this target. -/
def TuringSharpPHard (g : List Bool → ℕ) : Prop := ∀ f ∈ SharpP, f ≤ₜ g

end RelativizedClasses
