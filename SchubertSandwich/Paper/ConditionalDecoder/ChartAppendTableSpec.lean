import SchubertSandwich.Paper.ConditionalDecoder.ChartAppendTable

/-! # The packed table append is the ordered semantic composition -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming RealAlgebraicSets

/-- Read the unary number of gates from the table header. -/
theorem chartProgramWord_count {ι : Type*} {p : TargetRationalProgram ι}
    (index : ι → ℕ) (lits : RationalProgramLiterals p) :
    (pairFst (chartProgramWord index lits)).length = p.size := by
  simp [chartProgramWord, bitstringListCode]

private theorem range_records_eq_ofFn {n : ℕ} (entry : ℕ → List Bool) :
    (List.range n).flatMap (fun i => pair (entry i) []) =
      bitstringListBody (List.ofFn (fun i : Fin n => entry i.val)) := by
  have hmap : List.ofFn (fun i : Fin n => entry i.val) = (List.range n).map entry := by
    apply List.ext_getElem
    · simp
    · intro j _ _
      rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  rw [hmap, bitstringListBody, List.flatMap_map]

private theorem chartProgramWord_readBody {ι : Type*} {p : TargetRationalProgram ι}
    (index : ι → ℕ) (lits : RationalProgramLiterals p) :
    pairSnd (chartProgramWord index lits) =
      bitstringListBody (List.ofFn fun i => chartArithmeticGateWord index (lits.literal i)
        (p.gate i)) := by
  simp [chartProgramWord, bitstringListCode]

/-- Relocating the numbered second program produces exactly the concatenated programs' code. -/
theorem appendChartTable_spec {ι : Type*} {p : TargetRationalProgram ι}
    {q : TargetRationalProgram (ι ⊕ Fin p.size)} (index : ι → ℕ) (coords : ℕ)
    (hi : ∀ i, index i < coords)
    (first : RationalProgramLiterals p) (second : RationalProgramLiterals q) :
    appendChartTable coords (chartProgramWord index first)
      (chartProgramWord (chartSegmentCoordinate coords index) second) =
      chartProgramWord index (first.append second) := by
  unfold appendChartTable
  dsimp only
  rw [chartProgramWord_count, chartProgramWord_count, chartProgramWord_readBody,
    range_records_eq_ofFn]
  conv_rhs => unfold chartProgramWord bitstringListCode
  simp only [List.length_ofFn]
  apply congrArg (pair (List.replicate (p.size + q.size) true))
  let before (j : Fin p.size) := chartArithmeticGateWord index (first.literal j) (p.gate j)
  let after (j : Fin q.size) := relocateChartGate coords p.size
    (bitstringListAt (chartProgramWord (chartSegmentCoordinate coords index) second) j.val)
  let both (j : Fin (p.size + q.size)) := chartArithmeticGateWord index
    ((first.append second).literal j) ((p.append q).gate j)
  change bitstringListBody (List.ofFn before) ++ bitstringListBody (List.ofFn after) =
    bitstringListBody (List.ofFn both)
  have hb (j : Fin p.size) : both (j.castAdd q.size) = before j := by
    simp only [both, before, TargetRationalProgram.append, RationalProgramLiterals.append,
      Fin.addCases_left]
  have ha (j : Fin q.size) : both (j.natAdd p.size) = after j := by
    unfold after
    rw [chartProgramWord_get]
    unfold relocateChartGate
    rw [retargetChartGateWord_spec (chartSegmentCoordinate coords index) index
      (chartSegmentWire p.size j.val) (appendChartWire coords p.size) _ _ (appendChartWire_spec
        index hi)]
    simp only [both, TargetRationalProgram.append, RationalProgramLiterals.append,
      Fin.addCases_right]
    rfl
  have hl : List.ofFn both = List.ofFn before ++ List.ofFn after := by
    rw [List.ofFn_add]
    congr 1
    · exact congrArg List.ofFn (funext hb)
    · exact congrArg List.ofFn (funext ha)
  simp only [hl, bitstringListBody, List.flatMap_append]

end Sandwich
