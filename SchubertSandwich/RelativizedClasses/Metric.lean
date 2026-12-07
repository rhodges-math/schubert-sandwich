import SchubertSandwich.RelativizedClasses.CountEncoding
import SchubertSandwich.RelativizedClasses.Counting

/-! # Polynomial-time metric reductions of counting functions

A metric reduction computes one query and then computes the exact binary result from the original
input paired with that query's binary answer. Both programs are uniform polynomial-time functions.
-/

namespace RelativizedClasses

open Complexity

/-- One FP query and one FP postprocessor compute the first counting function from the second. -/
structure MetricReduction (f g : List Bool → ℕ) where
  /-- The unique oracle query computed from the original input. -/
  query : List Bool → List Bool
  /-- The postprocessor on the original input paired with the binary oracle answer. -/
  finish : List Bool → List Bool
  /-- Query construction is polynomial-time. -/
  query_mem_FP : query ∈ FP
  /-- Postprocessing is polynomial-time. -/
  finish_mem_FP : finish ∈ FP
  /-- On the true answer the postprocessor returns the canonical binary value. -/
  correct : ∀ x, finish (pair x (binaryCountCode (g (query x)))) = binaryCountCode (f x)

/-- Every query of this metric reduction belongs to the indicated oracle domain. -/
def MetricReduction.QueryIn {f g : List Bool → ℕ} (r : MetricReduction f g)
    (language : Language) : Prop := ∀ x, r.query x ∈ language

/-- Polynomial-time metric reducibility of natural-valued functions. -/
def MetricReduces (f g : List Bool → ℕ) : Prop := Nonempty (MetricReduction f g)

/-- Notation for polynomial-time metric reducibility. -/
scoped infix:50 " ≤ₘ " => MetricReduces

/-- Every machine-defined polynomial witness count admits a metric reduction to this function. -/
def MetricSharpPHard (g : List Bool → ℕ) : Prop := ∀ f ∈ SharpP, f ≤ₘ g

/-- Counting membership and metric hardness together define metric counting completeness. -/
def MetricSharpPComplete (g : List Bool → ℕ) : Prop := g ∈ SharpP ∧ MetricSharpPHard g

/-- A parsimonious FP query is a metric reduction with the binary answer as its output. -/
def MetricReduction.single {f g : List Bool → ℕ} (query : List Bool → List Bool)
    (hquery : query ∈ FP) (hcorrect : ∀ x, g (query x) = f x) : MetricReduction f g where
  query := query
  finish := pairSnd
  query_mem_FP := hquery
  finish_mem_FP := pairSnd_mem_FP
  correct x := by rw [pairSnd_pair, hcorrect]


end RelativizedClasses
