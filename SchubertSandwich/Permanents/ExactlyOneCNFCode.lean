import SchubertSandwich.Permanents.ExactlyOneGateFP
import SchubertSandwich.Permanents.ExactlyOneCNFReduction
import SchubertSandwich.Permanents.ExactlyOneIncidenceCount

/-! # The polynomial-time exactly-one instance -/

namespace Permanents

open Complexity Complexity.SAT

private def appendTrueUnitCode (wire : List Bool) : List Bool :=
  let width := (pairFst wire).length
  pair (List.replicate (width + 1) true) (pairSnd wire ++ (CNF.encode [[⟨true, width⟩]]))

private theorem appendTrueUnitCode_mem_FP : appendTrueUnitCode ∈ FP :=
  mem_FP_pair ((UnaryFn.length pairFst_mem_FP).add (UnaryFn.const 1)).mem_FP
    (Cobham.appendFn_mem_FP pairSnd_mem_FP
      (unitClause_encode_mem_FP true (UnaryFn.length pairFst_mem_FP)))

private theorem appendTrueUnitCode_boundedCNFCode (n : ℕ) (f : CNF) :
    appendTrueUnitCode (boundedCNFCode n f) = boundedCNFCode (n + 1) (f ++ [[⟨true, n⟩]]) := by
  simp only [appendTrueUnitCode, boundedCNFCode, pairFst_pair, pairSnd_pair, List.length_replicate,
    CNF.encode_append]

/-- The canonical width-three wire goes to the bounded ternary exactly-one instance. -/
def exactlyOneCNFCode (wire : List Bool) : List Bool :=
  if cnfClauseCount (pairSnd wire) = 0 then appendTrueUnitCode wire
  else exactlyOneGateCode wire

/-- The gate construction and the empty-conjunction branch are computable in polynomial time. -/
theorem exactlyOneCNFCode_mem_FP : exactlyOneCNFCode ∈ FP := by
  exact FPPred.ite_mem_FP
    (FPPred.eq (cnfClauseCount_unary pairSnd_mem_FP) (UnaryFn.const 0))
    appendTrueUnitCode_mem_FP exactlyOneGateCode_mem_FP

/-- The bitstring transformation implements the parsimonious typed conversion. -/
theorem exactlyOneCNFCode_boundedCNFCode (n : ℕ) (f : CNF) (h : CNFThree f) :
    exactlyOneCNFCode (boundedCNFCode n f) =
      boundedCNFCode (exactlyOneCNF n f).1 (exactlyOneCNF n f).2 := by
  rw [exactlyOneCNFCode, boundedCNFCode, pairSnd_pair, cnfClauseCount_encode]
  change (if f.length = 0 then appendTrueUnitCode (boundedCNFCode n f)
    else exactlyOneGateCode (boundedCNFCode n f)) = _
  cases f with
  | nil =>
    rw [ite_eq_left (show ([] : CNF).length = 0 from rfl), appendTrueUnitCode_boundedCNFCode]
    rfl
  | cons c cs =>
    rw [ite_eq_right (by simp), exactlyOneGateCode_boundedCNFCode _ _ h]
    rfl

/-- The exact-one clause system read from the output of the parsimonious conversion. -/
def exactlyOneClauseSystem (n : ℕ) (f : CNF) (h : CNFInWidth n f) :
    ClauseSystem (exactlyOneCNF n f).1 (exactlyOneCNF n f).2.length
      (exactlyOneCNF n f).2.flatten.length :=
  cnfClauseSystem _ _ (exactlyOneCNF_inWidth n f h)

/-- The clause-system conversion preserves counts and has precisely the required arities. -/
theorem exactlyOneClauseSystem_spec (n : ℕ) (f : CNF) (h : CNFInWidth n f) :
    (exactlyOneClauseSystem n f h).exactCount = countCNF n f ∧
      0 < (exactlyOneCNF n f).1 ∧ 0 < (exactlyOneCNF n f).2.length ∧
      ∀ c, 1 ≤ fibreCount (exactlyOneClauseSystem n f h).clause c ∧
        fibreCount (exactlyOneClauseSystem n f h).clause c ≤ 3 := by
  have hnonempty := exactlyOneCNF_nonempty n f h
  refine ⟨?_, hnonempty.1, hnonempty.2, fun c => ?_⟩
  · exact (cnfClauseSystem_exactCount _ _ _).trans (exactlyOneCNF_count n f h)
  · unfold exactlyOneClauseSystem
    rw [cnfClauseSystem_fibreCount]
    exact exactlyOneCNF_shape n f _ (List.getElem_mem c.isLt)

/-- The clause conversion is polynomial-time and preserves the count with arities one to three. -/
theorem exactlyOneConstraints_spec :
    (∀ x y z p q r : Bool,
      ExactlyOne [!x, z, p] ∧ ExactlyOne [!y, z, q] ∧ ExactlyOne [p, q, r] ↔
        z = (x && y) ∧ p = (x && !y) ∧ q = (!x && y) ∧ r = (x == y)) ∧
    exactlyOneCNFCode ∈ FP ∧
    ∀ (n : ℕ) (formula : CNF), CNFInWidth n formula → CNFThree formula →
      let output := exactlyOneCNF n formula
      exactlyOneCNFCode (boundedCNFCode n formula) = boundedCNFCode output.1 output.2 ∧
      exactCNFCount output.1 output.2 = countCNF n formula ∧
      CNFInWidth output.1 output.2 ∧
      (∀ c ∈ output.2, 1 ≤ c.length ∧ c.length ≤ 3) ∧
      AssignmentExtension n (output.1 - n) (fun a => formula.eval a = true)
        (fun a => exactCNFEval a output.2) ∧
      output.1 ≤ n + 8 * formula.length + 1 ∧ output.2.length ≤ 11 * formula.length + 1 := by
  refine ⟨exactlyOneAndGate_spec, exactlyOneCNFCode_mem_FP, fun n f hw hthree => ?_⟩
  refine ⟨exactlyOneCNFCode_boundedCNFCode n f hthree, exactlyOneCNF_count n f hw,
    exactlyOneCNF_inWidth n f hw, exactlyOneCNF_shape n f, exactlyOneCNF_extension n f hw, ?_⟩
  cases f with
  | nil => simp [exactlyOneCNF]
  | cons c cs =>
    obtain ⟨hn, hlen⟩ := exactGateStage_linear n (c :: cs) hthree
    exact ⟨hn.trans (Nat.le_succ _), hlen.trans (Nat.le_succ _)⟩

end Permanents
