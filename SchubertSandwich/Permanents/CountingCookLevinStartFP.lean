import SchubertSandwich.Permanents.CountingCookLevinInitialFP

/-!
# The polynomial-time free initial-family emitter

One state unit, three head units and the bounded cell loop emit the replacement start family. Only
the declared witness cells emit binary clauses; all other cells preserve their template symbols.
-/

noncomputable section

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- The whole free initial-configuration family has a closed polynomial-time bitstring emitter. -/
theorem freeStartClausesF_encode_mem_FP (N : NTM 1) {steps width : List Bool → ℕ}
    {fixedPrefix : List Bool → List Bool} (hsteps : UnaryFn steps) (hprefix : fixedPrefix ∈ FP)
    (hwidth : UnaryFn width) :
    (fun z => CNF.encode (freeStartClausesF N (steps z) (fixedPrefix z) (width z))) ∈ FP := by
  let positions : List Bool → ℕ := fun z =>
    steps z + (fixedPrefix z ++ List.replicate (width z) false).length + 1
  have htemplate := Cobham.appendFn_mem_FP hprefix (hwidth.replicate_mem_FP false)
  have hpositions : UnaryFn positions := (hsteps.add (UnaryFn.length htemplate)).add
    (UnaryFn.const 1)
  have hstate := unitClause_encode_mem_FP true
    (vStateF_unary (UnaryFn.const (Fintype.card N.Q)) hsteps hpositions
      (UnaryFn.const 0) (UnaryFn.const (stateIdx N N.qstart)))
  have hheadBody := unitClause_encode_mem_FP true
    (vHeadF_unary (UnaryFn.const (Fintype.card N.Q)) (hsteps.comp pairFst_mem_FP)
      (hpositions.comp pairFst_mem_FP) (UnaryFn.const 0) UnaryFn.index (UnaryFn.const 0))
  have hheads : (fun z => (List.range 3).flatMap fun tape => CNF.encode [[⟨true,
      vHeadF (Fintype.card N.Q) (steps z) (positions z) 0 tape 0⟩]]) ∈ FP := by
    refine mem_FP_of_eq (flatMap_range_mem_FP hheadBody (UnaryFn.const 3).mem_FP) fun z => ?_
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  have hroot := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have hcellEntry := freeInputClauseF_encode_mem_FP (UnaryFn.const (Fintype.card N.Q))
    (hsteps.comp hroot) (hpositions.comp hroot) (mem_FP_comp hroot hprefix)
    (hwidth.comp hroot) (UnaryFn.index.comp pairFst_mem_FP) UnaryFn.index
  have hcellTape : (fun y => (List.range (positions (pairFst y) + 1)).flatMap fun position =>
      CNF.encode [freeInputClauseF (Fintype.card N.Q)
      (steps (pairFst y)) (positions (pairFst y)) (fixedPrefix (pairFst y))
      (width (pairFst y)) (pairSnd y).length position]) ∈ FP := by
    refine mem_FP_of_eq (flatMap_range_mem_FP hcellEntry
      ((hpositions.comp pairFst_mem_FP).add (UnaryFn.const 1)).mem_FP) fun y => ?_
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  have hcells : (fun z => (List.range 3).flatMap fun tape =>
      (List.range (positions z + 1)).flatMap fun position =>
      CNF.encode [freeInputClauseF (Fintype.card N.Q) (steps z) (positions z)
        (fixedPrefix z) (width z) tape position]) ∈ FP := by
    refine mem_FP_of_eq (flatMap_range_mem_FP hcellTape (UnaryFn.const 3).mem_FP) fun z => ?_
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hstate hheads) hcells)
    fun z => ?_
  simp only [freeStartClausesF, CNF.encode_cons, CNF.encode_nil, CNF.encode_append,
    cnfEncode_map, cnfEncode_flatMap, List.append_nil, List.append_assoc, positions]

end Permanents
