import SchubertSandwich.Permanents.ValiantGraphCount
import SchubertSandwich.Permanents.ValiantGraphFP
import SchubertSandwich.Permanents.CountingCookLevinEncoding
import SchubertSandwich.Permanents.BoundedCNFExtension
import SchubertSandwich.Permanents.SignedPermanentMetric
import SchubertSandwich.Permanents.PermanentMembership
import SchubertSandwich.RelativizedClasses.CountAnswerShift
import SchubertSandwich.RelativizedClasses.MetricComposition

/-!
# Metric counting completeness of the zero-one permanent

The deterministic tableau gives an exact finite formula count. The signed graph multiplies that
count by one factor of two per occurrence; dropping those binary digits recovers the original count.
-/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT RelativizedClasses Encodings

/-- Signed permanent evaluation is hard for machine-defined polynomial witness counts. -/
theorem signedPermanent_metric_hard : MetricSharpPHard signedPermanent := by
  intro f hf
  obtain ⟨width, hwidth, formula, hformula, hcount⟩ := sharpP_parsimonious_formula hf
  let upper z := width z + (formula z).encode.length + 1
  let padded z := extendCNFVariables (width z) (upper z) (formula z)
  have hupper : UnaryFn upper := (hwidth.add (UnaryFn.length hformula)).add (UnaryFn.const 1)
  have hpadded : (fun z => (padded z).encode) ∈ FP :=
    extendCNFVariables_encode_mem_FP hwidth hupper hformula
  let query z := valiantGraphCode (upper z) (padded z).encode
  let digits z := cnfLiteralCount (padded z).encode
  have hquery : query ∈ FP := valiantGraphCode_mem_FP hupper hpadded
  have hdigits : UnaryFn digits := cnfLiteralCount_unary hpadded
  refine ⟨{
    query := query
    finish := shiftCountAnswer digits
    query_mem_FP := hquery
    finish_mem_FP := shiftCountAnswer_mem_FP hdigits
    correct := ?_ }⟩
  intro input
  rw [shiftCountAnswer_pair]
  apply congrArg binaryCountCode
  have hvars : ∀ clause ∈ padded input, ∀ l ∈ clause, l.var < upper input := by
    intro clause hc l hl
    exact extendCNFVariables_var_lt (width input) (formula input) hc hl
  rw [signedPermanent_valiantGraphCode (upper input) (padded input) hvars]
  rw [show digits input = (padded input).flatten.length from cnfLiteralCount_encode _]
  rw [Nat.mul_div_cancel_left _ (by positivity : 0 < 2 ^ (padded input).flatten.length)]
  exact (countCNF_extend (by dsimp only [upper]; omega) (formula input)).trans (hcount input)

/-- Zero-one permanent evaluation is hard under polynomial-time metric reductions. -/
theorem perm01_metric_hard : MetricSharpPHard perm01 := by
  intro f hf
  exact MetricReduces.trans (signedPermanent_metric_hard f hf)
    ⟨signedPermanentMetricReduction⟩

/-- The zero-one permanent belongs to and is complete for the machine-defined counting class. -/
theorem perm01_metric_complete : MetricSharpPComplete perm01 :=
  ⟨perm01_mem_SharpP, perm01_metric_hard⟩

end Permanents
