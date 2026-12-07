import SchubertSandwich.Permanents.ValiantGraphCode
import SchubertSandwich.Permanents.ValiantSubdivisionFP
import SchubertSandwich.Permanents.ValiantBaseFP
import SchubertSandwich.Permanents.ValiantSystemFP

/-!
# The complete clause graph has a uniform polynomial-time encoder

Occurrence readers and bounded successor searches supply the original cycle edges. The private
subdivision and XOR writers then emit the signed matrix code at its computed unary order.
-/

namespace Permanents

open Complexity LinearProgramming

/-- FP formula streams and unary variable bounds give a closed FP signed-graph encoder. -/
theorem valiantGraphCode_mem_FP {V : List Bool → ℕ} {Z : List Bool → List Bool}
    (hV : UnaryFn V) (hZ : Z ∈ FP) :
    (fun z => valiantGraphCode (V z) (Z z)) ∈ FP := by
  let C z := cnfClauseCount (Z z)
  let M z := cnfLiteralCount (Z z)
  let B z := V z + C z + 2 * M z
  let context (wire : List Bool) := pairFst (pairFst wire)
  have hcontext : context ∈ FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hcontext4 := mem_FP_comp hcontext hcontext
  have hC : UnaryFn C := cnfClauseCount_unary hZ
  have hM : UnaryFn M := cnfLiteralCount_unary hZ
  have hB : UnaryFn B := (hV.add hC).add ((UnaryFn.const 2).mul hM)
  have hI := UnaryFn.index.comp pairFst_mem_FP
  have hJ := UnaryFn.index
  have hZ4 := mem_FP_comp hcontext4 hZ
  have hZ5 := mem_FP_comp pairFst_mem_FP hZ4
  have hv4 := cnfLiteralVariable_unary hZ5 UnaryFn.index
  have hc4 := cnfLiteralClause_unary hZ5 UnaryFn.index
  have hs4 := cnfLiteralSign_mem_FP hZ5 UnaryFn.index
  have hbase4 := clauseBaseEntry_word_mem_FP
    (var := fun wire j => cnfLiteralVariable (Z (context (context wire))) j)
    (clause := fun wire j => cnfLiteralClause (Z (context (context wire))) j)
    (sign := fun wire j => cnfLiteralSign (Z (context (context wire))) j)
    (hV.comp hcontext4) (hC.comp hcontext4) (hM.comp hcontext4) hI hJ hv4 hc4 hs4
  have htarget4 := clauseTarget_unary
    (L := fun wire j => cnfLiteralVariable (Z (context (context wire))) j)
    (S := fun wire j => cnfLiteralSign (Z (context (context wire))) j)
    (hV.comp hcontext4) (hC.comp hcontext4) (hM.comp hcontext4) hI hJ hv4 hs4
  have hsub := subdivisionEntry_word_mem_FP
    (A := fun wire i j => clauseBaseEntry (V (context wire)) (C (context wire))
      (M (context wire)) (cnfLiteralVariable (Z (context wire)))
      (cnfLiteralClause (Z (context wire))) (cnfLiteralSign (Z (context wire))) i j)
    (target := fun wire => clauseTarget (V (context wire)) (C (context wire))
      (M (context wire)) (cnfLiteralVariable (Z (context wire)))
      (cnfLiteralSign (Z (context wire))))
    (hB.comp hcontext) (hM.comp hcontext) hI hJ hbase4 htarget4
  have hsource := clauseSource_unary (hV.comp hcontext) (hC.comp hcontext)
    (hM.comp hcontext) hI hJ
  have htarget := ((hB.comp hcontext).add ((UnaryFn.const 2).mul hI)).add hJ
  exact xorSystemMatrix_code_mem_FP (hB.add ((UnaryFn.const 2).mul hM)) hM
    hsub hsource htarget

end Permanents
