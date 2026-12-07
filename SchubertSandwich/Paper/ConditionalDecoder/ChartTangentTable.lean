import SchubertSandwich.Paper.ConditionalDecoder.ChartTangentReads
import SchubertSandwich.Paper.ConditionalDecoder.OrderedBundleWords
import SchubertSandwich.Paper.ConditionalDecoder.ChartBundleExtension

/-! # Append a row of coordinate derivatives for one original arithmetic gate -/

noncomputable section

namespace Sandwich

open Complexity Encodings

/-- One ordered local bundle for the derivatives of the current gate. -/
def chartTangentBundle (coordinates : ℕ) (gate prior : List Bool) : List Bool :=
  let extended := coordinates + (pairFst (pairFst prior)).length
  orderedBundleWord extended coordinates 8 4
    (fun j => chartTangentTerm coordinates extended j (pairSnd prior) gate)

/-- The local bundle is built with eight gates per direction for its unary cap. -/
theorem chartTangentBundle_mem_FP {C : List Bool → ℕ} {G A : List Bool → List Bool}
    (hc : UnaryFn C) (hg : G ∈ FP) (ha : A ∈ FP) :
    (fun x => chartTangentBundle (C x) (G x) (A x)) ∈ FP := by
  let extended (x : List Bool) := C x + (pairFst (pairFst (A x))).length
  let entry (x : List Bool) (j : ℕ) := chartTangentTerm (C x) (extended x) j (pairSnd (A x)) (G x)
  have extra : UnaryFn extended :=
    hc.add (UnaryFn.length (mem_FP_comp (mem_FP_comp ha pairFst_mem_FP) pairFst_mem_FP))
  have read : (fun x => entry (pairFst x) (pairSnd x).length) ∈ FP :=
    chartTangentTerm_mem_FP (hc.comp pairFst_mem_FP) (extra.comp pairFst_mem_FP)
      (UnaryFn.length pairSnd_mem_FP) (mem_FP_comp (mem_FP_comp pairFst_mem_FP ha) pairSnd_mem_FP)
      (mem_FP_comp pairFst_mem_FP hg)
  exact orderedBundleWord_mem_FP (E := entry) extra hc (UnaryFn.const 8) (UnaryFn.const 4) read

/-- Add the new labelled arithmetic table before publishing its derivative row. -/
def chartTangentExtended (coordinates : ℕ) (gate prior : List Bool) : List Bool :=
  extendChartWireTable coordinates prior (chartTangentBundle coordinates gate prior)

/-- The previous derivative pointers are copied without relocating their arithmetic addresses. -/
theorem chartTangentExtended_mem_FP {C : List Bool → ℕ} {G A : List Bool → List Bool}
    (hc : UnaryFn C) (hg : G ∈ FP) (ha : A ∈ FP) :
    (fun x => chartTangentExtended (C x) (G x) (A x)) ∈ FP := by
  have h := extendChartWireTable_mem_FP (bits_mem_FP hc) ha (chartTangentBundle_mem_FP hc hg ha)
  simpa only [chartTangentExtended, Nat.fromBitsLE_bits] using h

private theorem singletonTable_mem_FP {A : List Bool → List Bool} (ha : A ∈ FP) :
    (fun x => bitstringListCode [A x]) ∈ FP := by
  have h := appendChartGate_mem_FP (constFn_mem_FP (bitstringListCode [])) ha
  refine mem_FP_of_eq h fun x => ?_
  simp [appendChartGate, joinBitstringTables_spec]

private def appendTangentPointers (word : List Bool) : List Bool :=
  let rows := pairFst word
  let compiled := pairSnd word
  pair (pairFst compiled) (joinBitstringTables rows (bitstringListCode [pairSnd compiled]))

private theorem appendTangentPointers_mem_FP : appendTangentPointers ∈ FP := by
  have hrows := pairFst_mem_FP
  have hprog := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have hnew := singletonTable_mem_FP (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP)
  exact mem_FP_pair hprog (joinBitstringTables_mem_FP hrows hnew)

/-- Retain earlier rows and store the current gate's derivative pointers at the new index. -/
def chartTangentRow (coordinates : ℕ) (gate prior : List Bool) : List Bool :=
  appendTangentPointers (pair (pairSnd prior) (chartTangentExtended coordinates gate prior))

/-- The complete update makes one bounded row compilation and appends its pointer word. -/
theorem chartTangentRow_mem_FP {C : List Bool → ℕ} {G A : List Bool → List Bool}
    (hc : UnaryFn C) (hg : G ∈ FP) (ha : A ∈ FP) :
    (fun x => chartTangentRow (C x) (G x) (A x)) ∈ FP := by
  have compiled := chartTangentExtended_mem_FP hc hg ha
  exact mem_FP_comp (mem_FP_pair (mem_FP_comp ha pairSnd_mem_FP) compiled)
    appendTangentPointers_mem_FP

/-- The update joins the previous rows with the new arithmetic output row. -/
theorem chartTangentRow_eq (coordinates : ℕ) (gate prior : List Bool) :
    let compiled := chartTangentExtended coordinates gate prior
    chartTangentRow coordinates gate prior =
      pair (pairFst compiled) (joinBitstringTables (pairSnd prior) (bitstringListCode [pairSnd
        compiled])) := by
  simp [chartTangentRow, appendTangentPointers]

end Sandwich
