import SchubertSandwich.Encodings.AdjacentSortingLoop
import SchubertSandwich.Encodings.InversionCount

/-!
# Polynomial-time bounded sorting-word metadata

A capped parsed vector fits one fixed polynomial word width. Its inversion count determines
the number of iterations used to query the reverse of the least-descent sorting word.
-/

noncomputable section

namespace Encodings

open Complexity LinearProgramming

/-- A fixed polynomial word width for a vector whose entries are at most its dimension. -/
def sortingWidth (n : ℕ) : ℕ := n + 2

/-- Every capped vector entry fits the chosen unsigned sorting width. -/
theorem lt_two_pow_sortingWidth (n : ℕ) : n < 2 ^ sortingWidth n :=
  (Nat.lt_two_pow_self : n < 2 ^ n).trans_le
    (Nat.pow_le_pow_right (by decide) (by unfold sortingWidth; omega))

/-- Initial fixed-width state for sorting one capped parsed list. -/
def boundedSortingState (reverse : Bool) (n listIndex : ℕ) (z : List Bool) : List Bool :=
  vecStr (sortingWidth n) (fun j => (boundedVectorEntry reverse n listIndex j z : ℤ)) n

/-- The parsed sorting state has one fixed-width word per finite vector coordinate. -/
theorem length_boundedSortingState (reverse : Bool) (n listIndex : ℕ) (z : List Bool) :
    (boundedSortingState reverse n listIndex z).length = n * sortingWidth n := length_vecStr _ _ _

/-- Initial bounded sorting states are polynomial-time. -/
theorem boundedSortingState_mem_FP (reverse : Bool)
    {Z : List Bool → List Bool} {N B : List Bool → ℕ}
    (hZ : Z ∈ FP) (hN : UnaryFn N) (hB : UnaryFn B) :
    (fun z => boundedSortingState reverse (N z) (B z) (Z z)) ∈ FP := by
  apply vecStr_mem_FP hN
  exact WordFn.ofNat ((hN.add (UnaryFn.const 2)).comp pairFst_mem_FP)
    (boundedVectorEntry_unary reverse (mem_FP_comp pairFst_mem_FP hZ)
      (hN.comp pairFst_mem_FP) (hB.comp pairFst_mem_FP) UnaryFn.idx)

/-- Query the reversed least-descent word using only the parsed vector and its inversion count. -/
def boundedSortingQuery (reverse : Bool) (n listIndex query : ℕ) (z : List Bool) : ℕ :=
  adjacentSortingQuery n (fun j => boundedVectorEntry reverse n listIndex j z)
    (boundedTripleInversionCount reverse n listIndex z) query


/-- Reverse least-descent word queries are polynomial-time on all encoded inputs. -/
theorem boundedSortingQuery_unary (reverse : Bool)
    {Z : List Bool → List Bool} {N B Q : List Bool → ℕ}
    (hZ : Z ∈ FP) (hN : UnaryFn N) (hB : UnaryFn B) (hQ : UnaryFn Q) :
    UnaryFn fun z => boundedSortingQuery reverse (N z) (B z) (Q z) (Z z) := by
  have hW := hN.add (UnaryFn.const 2)
  have hL := boundedTripleInversionCount_unary reverse hZ hN hB
  have hstate := boundedSortingState_mem_FP reverse hZ hN hB
  have hraw := adjacentSortingQueryStr_unary hN hW hL hQ hstate
    (fun z => length_boundedSortingState reverse (N z) (B z) (Z z))
  apply hraw.of_eq
  intro z
  exact adjacentSortingQueryStr_vecStr (N z) (sortingWidth (N z))
    (fun j => boundedVectorEntry reverse (N z) (B z) j (Z z))
    (fun j _ => (boundedVectorEntry_le reverse _ _ _ _).trans_lt (lt_two_pow_sortingWidth (N z)))
    (boundedTripleInversionCount reverse (N z) (B z) (Z z)) (Q z)

end Encodings
