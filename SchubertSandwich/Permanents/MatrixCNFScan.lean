import SchubertSandwich.Permanents.MatrixCNFPlan
import SchubertSandwich.Permanents.MatrixCNFEncode
import SchubertSandwich.Permanents.ValiantFormulaFieldsRead

/-! # Effective clause offsets and fresh variables

Counting the aligned SAT terminators identifies the literal span of each clause.
Prefix sums of gate counts give the first fresh variable for every clause.
-/

namespace Permanents

open Complexity Complexity.SAT LinearProgramming
open scoped BigOperators

/-- Number of literal occurrences preceding the indicated clause. -/
def cnfClauseLiteralBegin (code : List Bool) (i : ℕ) : ℕ :=
  if i = 0 then 0 else cnfClauseLiteralEnd code (i - 1)

/-- Number of literal occurrences of the indicated clause. -/
def cnfClauseLength (code : List Bool) (i : ℕ) : ℕ :=
  cnfClauseLiteralEnd code i - cnfClauseLiteralBegin code i

/-- The clause start is readable in unary polynomial time. -/
theorem cnfClauseLiteralBegin_unary {F : List Bool → List Bool} {I : List Bool → ℕ}
    (hF : F ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => cnfClauseLiteralBegin (F z) (I z)) :=
  UnaryFn.ite (FPPred.eq hI (UnaryFn.const 0)) (UnaryFn.const 0)
    (cnfClauseLiteralEnd_unary hF (hI.sub (UnaryFn.const 1)))

/-- The clause length is readable in unary polynomial time. -/
theorem cnfClauseLength_unary {F : List Bool → List Bool} {I : List Bool → ℕ}
    (hF : F ∈ FP) (hI : UnaryFn I) : UnaryFn (fun z => cnfClauseLength (F z) (I z)) :=
  (cnfClauseLiteralEnd_unary hF hI).sub (cnfClauseLiteralBegin_unary hF hI)

private theorem cnfClauseLiteralEnd_encode (F : CNF) (i : ℕ) (hi : i < F.length) :
    cnfClauseLiteralEnd F.encode i = (F.take i).flatten.length + F[i].length := by
  have hF : F.take i ++ F[i] :: F.drop (i + 1) = F := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have h := cnfClauseLiteralEnd_encode_prefix (F.take i) (F.drop (i + 1)) F[i]
  rw [hF, List.length_take, min_eq_left hi.le] at h
  exact h

/-- The start reads exactly the number of literals in earlier clauses. -/
theorem cnfClauseLiteralBegin_encode (F : CNF) (i : ℕ) (hi : i ≤ F.length) :
    cnfClauseLiteralBegin F.encode i = (F.take i).flatten.length := by
  cases i with
  | zero => rfl
  | succ i =>
    have hlt : i < F.length := by omega
    rw [cnfClauseLiteralBegin, ite_eq_right (Nat.succ_ne_zero _), Nat.succ_sub_one,
      cnfClauseLiteralEnd_encode F i hlt, List.take_succ_eq_append_getElem hlt]
    simp only [List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.length_append]

/-- The length read from a canonical wire equals the specified clause length. -/
theorem cnfClauseLength_encode (F : CNF) (i : ℕ) (hi : i < F.length) :
    cnfClauseLength F.encode i = F[i].length := by
  rw [cnfClauseLength, cnfClauseLiteralEnd_encode F i hi,
    cnfClauseLiteralBegin_encode F i hi.le, Nat.add_sub_cancel_left]

/-- Read both fields of the literal in a specified clause and local position. -/
def cnfReadLit (code : List Bool) (i j : ℕ) : Lit :=
  let occurrence := cnfClauseLiteralBegin code i + j
  ⟨cnfLiteralSign code occurrence, cnfLiteralVariable code occurrence⟩

/-- Canonical encoded literals are recovered from their clause and local position. -/
theorem cnfReadLit_encode (F : CNF) (i : ℕ) (hi : i < F.length)
    (j : ℕ) (hj : j < F[i].length) :
    cnfReadLit F.encode i j = F[i][j] := by
  let clause := F[i]
  have hclause : clause.take j ++ clause[j] :: clause.drop (j + 1) = clause := by
    rw [← List.drop_eq_getElem_cons hj, List.take_append_drop]
  have hF : F.take i ++ clause :: F.drop (i + 1) = F := by
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have h := cnfLiteralFields_encode_prefix (F.take i) (F.drop (i + 1))
    (clause.take j) (clause.drop (j + 1)) clause[j]
  dsimp only at h
  rw [hclause, hF, List.length_take, min_eq_left hj.le] at h
  simp only [cnfReadLit, cnfClauseLiteralBegin_encode F i hi.le, h.1, h.2.1]
  rfl

/-- Reading an indexed literal gives a polynomial-time sign and unary index. -/
theorem cnfReadLit_FP {F : List Bool → List Bool} {I J : List Bool → ℕ}
    (hF : F ∈ FP) (hI : UnaryFn I) (hJ : UnaryFn J) :
    LiteralFn (fun z => cnfReadLit (F z) (I z) (J z)) :=
  LiteralFn.read hF ((cnfClauseLiteralBegin_unary hF hI).add hJ)

/-- Each long clause's gate count belongs to unary polynomial time. -/
theorem threeCNFGateCount_unary {L : List Bool → ℕ} (hL : UnaryFn L) :
    UnaryFn (fun z => threeCNFGateCount (L z) false) := by
  refine (UnaryFn.ite (FPPred.lt (UnaryFn.const 3) hL)
    (hL.sub (UnaryFn.const 1)) (UnaryFn.const 0)).of_eq fun z => ?_
  simp [threeCNFGateCount]

/-- The width after the preceding clauses is the original width plus their gate counts. -/
def threeCNFScanWidth (width : ℕ) (code : List Bool) (i : ℕ) : ℕ :=
  width + ∑ j ∈ Finset.range i, threeCNFGateCount (cnfClauseLength code j) false

/-- The running variable index has a unary polynomial-time implementation. -/
theorem threeCNFScanWidth_unary {W I : List Bool → ℕ} {F : List Bool → List Bool}
    (hW : UnaryFn W) (hF : F ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => threeCNFScanWidth (W z) (F z) (I z)) := by
  have hlength := cnfClauseLength_unary (mem_FP_comp pairFst_mem_FP hF) UnaryFn.index
  refine hW.add ((hI.sum (threeCNFGateCount_unary hlength)).of_eq fun z => ?_)
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The scanned variable index agrees with the mathematical clause plan on canonical codes. -/
theorem threeCNFScanWidth_encode (width : ℕ) (F : CNF) (i : ℕ) (hi : i ≤ F.length) :
    threeCNFScanWidth width F.encode i = threeCNFPlanWidth width F i := by
  induction i with
  | zero => simp [threeCNFScanWidth, threeCNFPlanWidth]
  | succ i ih =>
    have hlt : i < F.length := by omega
    rw [threeCNFScanWidth, Finset.sum_range_succ, cnfClauseLength_encode F i hlt,
      ← Nat.add_assoc]
    change threeCNFScanWidth width F.encode i + threeCNFGateCount F[i].length false = _
    rw [ih hlt.le, threeCNFPlanWidth, threeCNFPlanWidth,
      List.take_succ_eq_append_getElem hlt, List.map_append, List.sum_append]
    simp [Nat.add_assoc]

end Permanents
