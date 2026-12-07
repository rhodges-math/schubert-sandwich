import SchubertSandwich.Permanents.MatrixCNFScan
import SchubertSandwich.Permanents.CountingCookLevinEncoding

/-! # Clause batches with consecutive new variables

The typed conversion processes clauses in order. A wire encoder reads any one clause
directly and finds its first fresh variable from the sum of earlier batch sizes.
-/

namespace Permanents

open Complexity Complexity.SAT LinearProgramming
open scoped BigOperators

/-- Emit consecutive clause batches and return the resulting full variable width. -/
def clauseBatches (fresh : ℕ → ℕ) (emit : ℕ → Clause → CNF) : ℕ → CNF → ℕ × CNF
  | n, [] => (n, [])
  | n, c :: rest =>
    let tail := clauseBatches fresh emit (n + fresh c.length) rest
    (tail.1, emit n c ++ tail.2)

/-- The first available variable after the preceding clauses. -/
def clauseBatchWidth (fresh : ℕ → ℕ) (n : ℕ) (f : CNF) (i : ℕ) : ℕ :=
  n + ((f.take i).map (fun c => fresh c.length)).sum

/-- The recursive batch width equals the width obtained by counting all fresh variables. -/
theorem clauseBatches_fst (fresh : ℕ → ℕ) (emit : ℕ → Clause → CNF) (n : ℕ) (f : CNF) :
    (clauseBatches fresh emit n f).1 = clauseBatchWidth fresh n f f.length := by
  induction f generalizing n with
  | nil => rfl
  | cons c rest ih =>
    rw [clauseBatches, ih]
    simp [clauseBatchWidth, Nat.add_assoc]

/-- The batch stream is the concatenation of the indexed clauses and their prefix widths. -/
theorem clauseBatches_snd (fresh : ℕ → ℕ) (emit : ℕ → Clause → CNF) (n : ℕ) (f : CNF) :
    (clauseBatches fresh emit n f).2 =
      (List.range f.length).flatMap fun i =>
        emit (clauseBatchWidth fresh n f i) (f[i]?.getD []) := by
  induction f generalizing n with
  | nil => rfl
  | cons c rest ih =>
    rw [clauseBatches, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons,
      List.flatMap_map]
    simp only [clauseBatchWidth, List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero,
      List.getElem?_cons_zero, Option.getD_some]
    congr 1
    apply List.flatMap_congr
    intro i _
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons,
      List.getElem?_cons_succ, Nat.add_assoc]

/-- Compute the current variable index from the bounded formula wire. -/
def clauseBatchScanWidth (fresh : ℕ → ℕ) (n : ℕ) (code : List Bool) (i : ℕ) : ℕ :=
  n + ∑ j ∈ Finset.range i, fresh (cnfClauseLength code j)

/-- Scanning a prefix of encoding records computes its batch width in polynomial time. -/
theorem clauseBatchScanWidth_unary {fresh : ℕ → ℕ}
    (hfresh : ∀ {L : List Bool → ℕ}, UnaryFn L → UnaryFn (fresh ∘ L))
    {W I : List Bool → ℕ} {F : List Bool → List Bool}
    (hW : UnaryFn W) (hF : F ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => clauseBatchScanWidth fresh (W z) (F z) (I z)) := by
  have hread := cnfClauseLength_unary (mem_FP_comp pairFst_mem_FP hF) UnaryFn.index
  refine hW.add ((hI.sum (hfresh hread)).of_eq fun z => ?_)
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The scanned prefix sums agree with the typed batch widths on canonical formula codes. -/
theorem clauseBatchScanWidth_encode {read fresh : ℕ → ℕ} (n : ℕ) (f : CNF) (i : ℕ)
    (hi : i ≤ f.length) (h : ∀ c ∈ f, read c.length = fresh c.length) :
    clauseBatchScanWidth read n f.encode i = clauseBatchWidth fresh n f i := by
  induction i with
  | zero => simp [clauseBatchScanWidth, clauseBatchWidth]
  | succ i ih =>
    have hlt : i < f.length := by omega
    rw [clauseBatchScanWidth, Finset.sum_range_succ, cnfClauseLength_encode f i hlt,
      h _ (List.getElem_mem hlt), ← Nat.add_assoc]
    change clauseBatchScanWidth read n f.encode i + fresh f[i].length = _
    rw [ih hlt.le, clauseBatchWidth, clauseBatchWidth,
      List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append]
    simp [Nat.add_assoc]

/-- Write the new width and all clause batches through their indexed wire emitter. -/
def clauseBatchCode (fresh : ℕ → ℕ) (emit : List Bool → ℕ → ℕ → CNF)
    (wire : List Bool) : List Bool :=
  let f := pairSnd wire
  let count := cnfClauseCount f
  let width := clauseBatchScanWidth fresh (pairFst wire).length f
  boundedCNFCode (width count) ((List.range count).flatMap fun i => emit f i (width i))

/-- The wire transformation is polynomial time if its fresh sizes and one-clause writer are. -/
theorem clauseBatchCode_mem_FP {fresh : ℕ → ℕ} {emit : List Bool → ℕ → ℕ → CNF}
    (hsize : ∀ {L : List Bool → ℕ}, UnaryFn L → UnaryFn (fresh ∘ L))
    (hemit : ∀ {F : List Bool → List Bool} {I W : List Bool → ℕ},
      F ∈ FP → UnaryFn I → UnaryFn W → (fun z => (emit (F z) (I z) (W z)).encode) ∈ FP) :
    clauseBatchCode fresh emit ∈ FP := by
  have hW := UnaryFn.length pairFst_mem_FP
  have hF := pairSnd_mem_FP
  have hn := cnfClauseCount_unary hF
  have hout := clauseBatchScanWidth_unary hsize hW hF hn
  have hbody := flatMap_range_mem_FP'
    (e := fun z i => (emit (pairSnd z) i
      (clauseBatchScanWidth fresh (pairFst z).length (pairSnd z) i)).encode) hn
    (hemit (mem_FP_comp pairFst_mem_FP hF) UnaryFn.index
      (clauseBatchScanWidth_unary hsize (hW.comp pairFst_mem_FP)
        (mem_FP_comp pairFst_mem_FP hF) UnaryFn.index))
  refine mem_FP_of_eq (mem_FP_pair hout.mem_FP hbody) fun wire => ?_
  simp only [clauseBatchCode, boundedCNFCode, cnfEncode_flatMap]

/-- Agreement of the local emitters gives agreement on an entire canonical formula. -/
theorem clauseBatchCode_encode {read fresh : ℕ → ℕ}
    {scan : List Bool → ℕ → ℕ → CNF} {emit : ℕ → Clause → CNF}
    (n : ℕ) (f : CNF)
    (hsize : ∀ c ∈ f, read c.length = fresh c.length)
    (hemit : ∀ (i : ℕ) (hi : i < f.length) (w : ℕ), scan f.encode i w = emit w f[i]) :
    clauseBatchCode read scan (boundedCNFCode n f) =
      boundedCNFCode (clauseBatches fresh emit n f).1 (clauseBatches fresh emit n f).2 := by
  simp only [clauseBatchCode, boundedCNFCode, pairFst_pair, pairSnd_pair, List.length_replicate,
    cnfClauseCount_encode, clauseBatches_fst, clauseBatches_snd,
    clauseBatchScanWidth_encode n f _ le_rfl hsize]
  congr 2
  apply List.flatMap_congr
  intro i hi
  have h := List.mem_range.mp hi
  rw [clauseBatchScanWidth_encode n f _ h.le hsize, hemit _ h, List.getElem?_eq_getElem h,
    Option.getD_some]

end Permanents
