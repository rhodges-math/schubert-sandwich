import SchubertSandwich.Permanents.MatrixCNFScan
import SchubertSandwich.Permanents.CountingCookLevinEncoding

/-! # The polynomial-time width-three formula encoder

Each input clause is read through its occurrence interval. Gates are written in their
natural order and the unary header records the output's full variable domain.
-/

namespace Permanents

open Complexity Complexity.SAT LinearProgramming

private def scannedGate (code : List Bool) (i width gate : ℕ) : CNF :=
  orGateClauses (width + gate)
    (if gate = 0 then cnfReadLit code i 0 else ⟨true, width + gate - 1⟩)
    (cnfReadLit code i (gate + 1))

private theorem scannedGate_fp {F : List Bool → List Bool} {I W K : List Bool → ℕ}
    (hF : F ∈ FP) (hI : UnaryFn I) (hW : UnaryFn W) (hK : UnaryFn K) :
    (fun z => (scannedGate (F z) (I z) (W z) (K z)).encode) ∈ FP :=
  orGateClauses_encode_mem_FP (hW.add hK)
    (LiteralFn.ite (FPPred.eq hK (UnaryFn.const 0))
      (cnfReadLit_FP hF hI (UnaryFn.const 0))
      (LiteralFn.mkIndex true ((hW.add hK).sub (UnaryFn.const 1))))
    (cnfReadLit_FP hF hI (hK.add (UnaryFn.const 1)))

private def scannedClause (code : List Bool) (i width : ℕ) : CNF :=
  let len := cnfClauseLength code i
  let gates := threeCNFGateCount len false
  if gates = 0 then [(List.range len).map (cnfReadLit code i)]
  else (List.range gates).flatMap (scannedGate code i width) ++ [[⟨true, width + gates - 1⟩]]

private theorem scannedClause_fp {F : List Bool → List Bool} {I W : List Bool → ℕ}
    (hF : F ∈ FP) (hI : UnaryFn I) (hW : UnaryFn W) :
    (fun z => (scannedClause (F z) (I z) (W z)).encode) ∈ FP := by
  let len z := cnfClauseLength (F z) (I z)
  let gates z := threeCNFGateCount (len z) false
  have hlen : UnaryFn len := cnfClauseLength_unary hF hI
  have hgates : UnaryFn gates := threeCNFGateCount_unary hlen
  have hread := cnfReadLit_FP (mem_FP_comp pairFst_mem_FP hF)
    (hI.comp pairFst_mem_FP) UnaryFn.index
  have hshort := Cobham.appendFn_mem_FP
    (flatMap_range_mem_FP' (e := fun z j => Clause.encode [cnfReadLit (F z) (I z) j])
      hlen hread.encode)
    (constFn_mem_FP [true, false])
  have hbody := flatMap_range_mem_FP'
    (e := fun z j => (scannedGate (F z) (I z) (W z) j).encode) hgates
    (scannedGate_fp (mem_FP_comp pairFst_mem_FP hF)
      (hI.comp pairFst_mem_FP) (hW.comp pairFst_mem_FP) UnaryFn.index)
  have hlong := Cobham.appendFn_mem_FP hbody
    (unitClause_encode_mem_FP true ((hW.add hgates).sub (UnaryFn.const 1)))
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.eq hgates (UnaryFn.const 0)) hshort hlong)
    fun z => ?_
  have hscan : scannedClause (F z) (I z) (W z) =
      if gates z = 0 then [(List.range (len z)).map (cnfReadLit (F z) (I z))]
      else (List.range (gates z)).flatMap (scannedGate (F z) (I z) (W z)) ++
        [[⟨true, W z + gates z - 1⟩]] := rfl
  rw [hscan]
  by_cases hz : gates z = 0
  · simp only [ite_eq_left hz, CNF.encode_cons, CNF.encode_nil,
      List.append_nil, clauseEncode_map]
  · simp only [ite_eq_right hz, CNF.encode_append,
      cnfEncode_flatMap]

private theorem scannedGate_encode (F : CNF) (i width gate : ℕ) (hi : i < F.length)
    (hgate : gate + 1 < F[i].length) :
    scannedGate F.encode i width gate = threeCNFGateAt width F[i] gate := by
  have hzero : 0 < F[i].length := by omega
  rw [scannedGate, threeCNFGateAt, cnfReadLit_encode F i hi _ hzero,
    cnfReadLit_encode F i hi _ hgate, List.getElem?_eq_getElem hzero,
    List.getElem?_eq_getElem hgate, Option.getD_some, Option.getD_some]

private theorem scannedClause_encode (F : CNF) (i width : ℕ) (hi : i < F.length) :
    scannedClause F.encode i width = threeCNFClausePlan width F[i] false := by
  unfold scannedClause threeCNFClausePlan
  rw [cnfClauseLength_encode F i hi]
  by_cases hz : threeCNFGateCount F[i].length false = 0
  · rw [ite_eq_left hz, ite_eq_left hz]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range]
    · intro j _ hj
      rw [List.getElem_map, List.getElem_range, cnfReadLit_encode F i hi j hj]
  · rw [ite_eq_right hz, ite_eq_right hz]
    congr 1
    apply List.flatMap_congr
    intro gate hgate
    apply scannedGate_encode F i width gate hi
    have h := List.mem_range.mp hgate
    unfold threeCNFGateCount at h
    split at h <;> omega

/-- Convert an encoded bounded CNF to a bounded 3-CNF, including the explicit variable count. -/
def threeCNFCode (wire : List Bool) : List Bool :=
  let code := pairSnd wire
  let width := (pairFst wire).length
  let n := cnfClauseCount code
  boundedCNFCode (threeCNFScanWidth width code n)
    ((List.range n).flatMap fun i => scannedClause code i (threeCNFScanWidth width code i))

/-- The bounded 3-CNF encoder is an ordinary polynomial-time function on bitstrings. -/
theorem threeCNFCode_mem_FP : threeCNFCode ∈ FP := by
  have hW := UnaryFn.length pairFst_mem_FP
  have hF := pairSnd_mem_FP
  have hn := cnfClauseCount_unary hF
  have hout := threeCNFScanWidth_unary hW hF hn
  have hbody := flatMap_range_mem_FP'
    (e := fun z i => (scannedClause (pairSnd z) i
      (threeCNFScanWidth (pairFst z).length (pairSnd z) i)).encode) hn
    (scannedClause_fp (mem_FP_comp pairFst_mem_FP hF) UnaryFn.index
      (threeCNFScanWidth_unary (hW.comp pairFst_mem_FP)
        (mem_FP_comp pairFst_mem_FP hF) UnaryFn.index))
  refine mem_FP_of_eq (mem_FP_pair hout.mem_FP hbody) fun wire => ?_
  simp only [threeCNFCode, boundedCNFCode, cnfEncode_flatMap]

/-- The wire encoder implements the mathematical normalizer on canonical inputs. -/
theorem threeCNFCode_boundedCNFCode (width : ℕ) (F : CNF) :
    threeCNFCode (boundedCNFCode width F) =
      boundedCNFCode (threeCNFNormalize width F).1 (threeCNFNormalize width F).2 := by
  simp only [threeCNFCode, boundedCNFCode, pairSnd_pair, pairFst_pair, List.length_replicate,
    cnfClauseCount_encode, threeCNFNormalize_eq_plan, threeCNFPlan_eq_indexed,
    threeCNFScanWidth_encode _ _ _ le_rfl]
  congr 2
  apply List.flatMap_congr
  intro i hi
  have h := List.mem_range.mp hi
  rw [threeCNFScanWidth_encode width F i h.le, scannedClause_encode _ _ _ h,
    List.getElem?_eq_getElem h, Option.getD_some]

/-- The encoded normalizer takes bounded CNFs to width-three CNFs with the same count.
The declared domain includes unused variables, so the count is preserved on empty formulas too. -/
theorem threeCNFCode_spec (width : ℕ) (formula : CNF) (h : CNFInWidth width formula) :
    ∃ (size : ℕ) (output : CNF),
      threeCNFCode (boundedCNFCode width formula) = boundedCNFCode size output ∧
      CNFInWidth size output ∧ CNFThree output ∧ countCNF size output = countCNF width formula := by
  let result := threeCNFNormalize width formula
  exact ⟨result.1, result.2, threeCNFCode_boundedCNFCode width formula,
    threeCNFNormalize_spec width formula h⟩

end Permanents
