import SchubertSandwich.Encodings.AdjacentSorting
import SchubertSandwich.LinearProgramming.Vectors.Loop

/-!
# Bounded least-descent iteration and word queries

Repeated least-descent swaps use one fixed vector state. Querying a reversed removal word
requires only the state after the corresponding number of swaps, with no stored history.
-/

namespace Encodings

open Complexity LinearProgramming

/-- Iterate least adjacent-descent sorting for a fixed number of rounds. -/
def adjacentSortingIter (n : ℕ) (a : ℕ → ℕ) (K : ℕ) : ℕ → ℕ :=
  loopN (fun _ current => adjacentSortingStep n current) K a

/-- Iterated sorting preserves every property shared by the original finite vector entries. -/
theorem adjacentSortingIter_forall {n : ℕ} {a : ℕ → ℕ} {P : ℕ → Prop}
    (ha : ∀ j < n, P (a j)) (K : ℕ) : ∀ j < n, P (adjacentSortingIter n a K j) := by
  induction K with
  | zero => exact ha
  | succ K ih =>
    intro j hj
    exact ih _ (adjacentSourceIndex_lt _ hj)

/-- Iterated sorting depends only on the finite input prefix. -/
theorem adjacentSortingIter_congr {n : ℕ} {a b : ℕ → ℕ}
    (h : ∀ j < n, a j = b j) (K : ℕ) :
    ∀ j < n, adjacentSortingIter n a K j = adjacentSortingIter n b K j := by
  induction K with
  | zero => exact h
  | succ K ih => exact adjacentSortingStep_congr ih

/-- The first sorting step may be taken before the remaining fixed number of rounds. -/
theorem adjacentSortingIter_succ_left (n : ℕ) (a : ℕ → ℕ) (K : ℕ) :
    adjacentSortingIter n a (K + 1) = adjacentSortingIter n (adjacentSortingStep n a) K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change adjacentSortingStep n (adjacentSortingIter n a (K + 1)) =
      adjacentSortingStep n (adjacentSortingIter n (adjacentSortingStep n a) K)
    rw [ih]

/-- Fixed-width raw iteration of least adjacent-descent swaps. -/
def adjacentSortingIterStr (n W K : ℕ) (state : List Bool) : List Bool :=
  loopN (fun _ current => adjacentSortingStepStr n W current) K state


/-- Raw sorting iteration simulates every bounded natural-vector sorting iteration exactly. -/
theorem adjacentSortingIterStr_vecStr (n W : ℕ) (a : ℕ → ℕ)
    (ha : ∀ j < n, a j < 2 ^ W) (K : ℕ) :
    adjacentSortingIterStr n W K (vecStr W (fun j => (a j : ℤ)) n) =
      vecStr W (fun j => (adjacentSortingIter n a K j : ℤ)) n := by
  induction K with
  | zero => rfl
  | succ K ih =>
    change adjacentSortingStepStr n W
      (adjacentSortingIterStr n W K (vecStr W (fun j => (a j : ℤ)) n)) =
        vecStr W (fun j => (adjacentSortingStep n (adjacentSortingIter n a K) j : ℤ)) n
    rw [ih, adjacentSortingStepStr_vecStr n W (adjacentSortingIter n a K)
      (adjacentSortingIter_forall (n := n) (a := a) (P := fun m => m < 2 ^ W) ha K)]

/-- Fixed-state least-descent iteration is polynomial-time in a unary number of rounds. -/
theorem adjacentSortingIterStr_mem_FP {N W K : List Bool → ℕ} {X : List Bool → List Bool}
    (hN : UnaryFn N) (hW : UnaryFn W) (hK : UnaryFn K) (hX : X ∈ FP)
    (hlen : ∀ z, (X z).length = N z * W z) :
    (fun z => adjacentSortingIterStr (N z) (W z) (K z) (X z)) ∈ FP := by
  have hctx := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hstate := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hstep := adjacentSortingStepStr_mem_FP (hN.comp hctx) (hW.comp hctx) hstate
  exact loopN_mem_FP (step := fun z _ current => adjacentSortingStepStr (N z) (W z) current)
    hstep hX hK (hN.mul hW) (fun z _ s _ => length_adjacentSortingStepStr (N z) (W z) s) hlen

/-- Entry of the reversed sorting word after a known number of removal steps. -/
def adjacentSortingQuery (n : ℕ) (a : ℕ → ℕ) (length query : ℕ) : ℕ :=
  leastAdjacentDescent n (adjacentSortingIter n a (length - 1 - query))

/-- Reverse-word queries depend only on the finite input prefix. -/
theorem adjacentSortingQuery_congr {n : ℕ} {a b : ℕ → ℕ}
    (h : ∀ j < n, a j = b j) (length query : ℕ) :
    adjacentSortingQuery n a length query = adjacentSortingQuery n b length query := by
  apply leastAdjacentDescent_congr
  exact adjacentSortingIter_congr h _

/-- The corresponding raw fixed-width reverse-word query. -/
def adjacentSortingQueryStr (n W length query : ℕ) (state : List Bool) : ℕ :=
  rawAdjacentDescent n W (adjacentSortingIterStr n W (length - 1 - query) state)

/-- A reverse-word index query is polynomial-time without storing a sorting history. -/
theorem adjacentSortingQueryStr_unary {N W L Q : List Bool → ℕ} {X : List Bool → List Bool}
    (hN : UnaryFn N) (hW : UnaryFn W) (hL : UnaryFn L) (hQ : UnaryFn Q) (hX : X ∈ FP)
    (hlen : ∀ z, (X z).length = N z * W z) :
    UnaryFn fun z => adjacentSortingQueryStr (N z) (W z) (L z) (Q z) (X z) :=
  rawAdjacentDescent_unary hN hW
    (adjacentSortingIterStr_mem_FP hN hW ((hL.sub (UnaryFn.const 1)).sub hQ) hX hlen)

/-- Correct initial words give the exact mathematical reverse-word query. -/
theorem adjacentSortingQueryStr_vecStr (n W : ℕ) (a : ℕ → ℕ)
    (ha : ∀ j < n, a j < 2 ^ W) (length query : ℕ) :
    adjacentSortingQueryStr n W length query (vecStr W (fun j => (a j : ℤ)) n) =
      adjacentSortingQuery n a length query := by
  rw [adjacentSortingQueryStr, adjacentSortingIterStr_vecStr n W a ha,
    rawAdjacentDescent_vecStr n W _
      (adjacentSortingIter_forall (n := n) (a := a) (P := fun m => m < 2 ^ W) ha _)]
  rfl

end Encodings
