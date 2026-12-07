import SchubertSandwich.Encodings.Parse
import SchubertSandwich.LinearProgramming.Vectors.Search

/-!
# Least adjacent-descent sorting steps

The least decreasing adjacent pair is swapped. A vector with no descent is unchanged. Raw
fixed-width programs compare unsigned blocks and reassemble one fixed-length vector state.
-/

namespace Encodings

open Complexity LinearProgramming

/-- The least adjacent descent, with `n-1` as the no-descent sentinel. -/
def leastAdjacentDescent (n : ℕ) (a : ℕ → ℕ) : ℕ :=
  firstIdx (fun i => a (i + 1) < a i) (n - 1)


/-- A selected index below the sentinel is an decreasing adjacent pair. -/
theorem leastAdjacentDescent_spec (n : ℕ) (a : ℕ → ℕ) (h : leastAdjacentDescent n a < n - 1) :
    a (leastAdjacentDescent n a + 1) < a (leastAdjacentDescent n a) := firstIdx_spec h

/-- No smaller index is a decreasing adjacent pair. -/
theorem leastAdjacentDescent_min (n : ℕ) (a : ℕ → ℕ) {j : ℕ}
    (hj : j < leastAdjacentDescent n a) : ¬a (j + 1) < a j :=
  not_of_lt_firstIdx (p := fun k => a (k + 1) < a k) hj

/-- Least descent depends only on entries inside the finite vector. -/
theorem leastAdjacentDescent_congr {n : ℕ} {a b : ℕ → ℕ}
    (h : ∀ j < n, a j = b j) : leastAdjacentDescent n a = leastAdjacentDescent n b := by
  unfold leastAdjacentDescent
  apply firstIdx_congr
  intro j hj
  rw [h (j + 1) (by omega), h j (by omega)]

/-- The source coordinate of one entry after swapping the selected adjacent pair. -/
def adjacentSourceIndex (n descent j : ℕ) : ℕ :=
  if descent < n - 1 then
    if j = descent then descent + 1 else if j = descent + 1 then descent else j
  else j

/-- Every source coordinate used by a sorting step stays inside the original finite vector. -/
theorem adjacentSourceIndex_lt {n j : ℕ} (descent : ℕ) (hj : j < n) :
    adjacentSourceIndex n descent j < n := by
  unfold adjacentSourceIndex
  split_ifs <;> omega

/-- One least-descent sorting step on a naturally indexed vector. -/
def adjacentSortingStep (n : ℕ) (a : ℕ → ℕ) (j : ℕ) : ℕ :=
  a (adjacentSourceIndex n (leastAdjacentDescent n a) j)


/-- One sorting step depends only on the finite input prefix. -/
theorem adjacentSortingStep_congr {n : ℕ} {a b : ℕ → ℕ}
    (h : ∀ j < n, a j = b j) : ∀ j < n, adjacentSortingStep n a j = adjacentSortingStep n b j := by
  intro j hj
  unfold adjacentSortingStep
  rw [leastAdjacentDescent_congr h]
  exact h _ (adjacentSourceIndex_lt _ hj)

/-- Least adjacent descent in a raw vector of unsigned fixed-width words. -/
def rawAdjacentDescent (n W : ℕ) (state : List Bool) : ℕ :=
  firstIdx (fun i => binValLE (blockOf W state (i + 1)) < binValLE (blockOf W state i)) (n - 1)

/-- Least descent of a raw fixed-width state is a polynomial-time unary natural. -/
theorem rawAdjacentDescent_unary {N W : List Bool → ℕ} {X : List Bool → List Bool}
    (hN : UnaryFn N) (hW : UnaryFn W) (hX : X ∈ FP) :
    UnaryFn fun z => rawAdjacentDescent (N z) (W z) (X z) := by
  have hX1 := mem_FP_comp pairFst_mem_FP hX
  have hW1 := hW.comp pairFst_mem_FP
  have hread := blockOf_mem_FP hW1 hX1 UnaryFn.idx
  have hnext := blockOf_mem_FP hW1 hX1 (UnaryFn.idx.add (UnaryFn.const 1))
  have htest := fpred_binValLE_lt hnext hread (fun _ => by simp only [length_blockOf])
  apply UnaryFn.firstIdx_of_iff (hN.sub (UnaryFn.const 1)) htest
  intro z j _
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate, Function.comp_apply]

/-- The conditional adjacent source index is polynomial-time in unary arguments. -/
theorem adjacentSourceIndex_unary {N D J : List Bool → ℕ}
    (hN : UnaryFn N) (hD : UnaryFn D) (hJ : UnaryFn J) :
    UnaryFn fun z => adjacentSourceIndex (N z) (D z) (J z) :=
  UnaryFn.ite (FPPred.lt hD (hN.sub (UnaryFn.const 1)))
    (UnaryFn.ite (FPPred.eq hJ hD) (hD.add (UnaryFn.const 1))
      (UnaryFn.ite (FPPred.eq hJ (hD.add (UnaryFn.const 1))) hD hJ)) hJ

/-- Raw sorting step: reassemble the selected unsigned word blocks in swapped order. -/
def adjacentSortingStepStr (n W : ℕ) (state : List Bool) : List Bool :=
  (List.range n).flatMap fun j =>
    blockOf W state (adjacentSourceIndex n (rawAdjacentDescent n W state) j)

/-- A raw sorting step always has the fixed polynomial vector length. -/
theorem length_adjacentSortingStepStr (n W : ℕ) (state : List Bool) :
    (adjacentSortingStepStr n W state).length = n * W :=
  length_flatMap_range_const n W _ (fun _ => length_blockOf _ _ _)

/-- Reassembling the next unsigned sorting state is polynomial-time. -/
theorem adjacentSortingStepStr_mem_FP {N W : List Bool → ℕ} {X : List Bool → List Bool}
    (hN : UnaryFn N) (hW : UnaryFn W) (hX : X ∈ FP) :
    (fun z => adjacentSortingStepStr (N z) (W z) (X z)) ∈ FP := by
  have hd := rawAdjacentDescent_unary hN hW hX
  apply flatMap_range_mem_FP' hN
  exact blockOf_mem_FP (hW.comp pairFst_mem_FP) (mem_FP_comp pairFst_mem_FP hX)
    (adjacentSourceIndex_unary (hN.comp pairFst_mem_FP) (hd.comp pairFst_mem_FP) UnaryFn.idx)

/-- Correct unsigned words give exactly the mathematical least descent. -/
theorem rawAdjacentDescent_vecStr (n W : ℕ) (a : ℕ → ℕ)
    (ha : ∀ j < n, a j < 2 ^ W) :
    rawAdjacentDescent n W (vecStr W (fun j => (a j : ℤ)) n) = leastAdjacentDescent n a := by
  unfold rawAdjacentDescent leastAdjacentDescent
  apply firstIdx_congr
  intro j hj
  have hj0 : j < n := by omega
  have hj1 : j + 1 < n := by omega
  rw [blockOf_vecStr hj1, blockOf_vecStr hj0, word_natCast, word_natCast,
    binValLE_toBitsLE, binValLE_toBitsLE, Nat.mod_eq_of_lt (ha _ hj1),
    Nat.mod_eq_of_lt (ha _ hj0)]

/-- The raw sorting step encodes the exact mathematical adjacent-descent step. -/
theorem adjacentSortingStepStr_vecStr (n W : ℕ) (a : ℕ → ℕ)
    (ha : ∀ j < n, a j < 2 ^ W) :
    adjacentSortingStepStr n W (vecStr W (fun j => (a j : ℤ)) n) =
      vecStr W (fun j => (adjacentSortingStep n a j : ℤ)) n := by
  unfold adjacentSortingStepStr
  rw [rawAdjacentDescent_vecStr n W a ha]
  change ((List.range n).flatMap fun j => blockOf W (vecStr W (fun j => (a j : ℤ)) n)
    (adjacentSourceIndex n (leastAdjacentDescent n a) j)) =
      (List.range n).flatMap fun j => word W (adjacentSortingStep n a j : ℤ)
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  rw [blockOf_vecStr (adjacentSourceIndex_lt _ (List.mem_range.mp hj))]
  rfl

end Encodings
