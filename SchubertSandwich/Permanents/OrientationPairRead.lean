import SchubertSandwich.Permanents.OrientationGraphWire

/-! # Effective access to the formula and padded variable pairs -/

namespace Permanents

open Complexity

private theorem wireFormula_mem_FP {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    (fun z => orientationWireFormula (Z z)) ∈ FP :=
  mem_FP_comp (mem_FP_comp hZ pairFst_mem_FP) pairSnd_mem_FP

/-- The unary segment header is readable in polynomial time. -/
theorem orientationWireSegments_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => orientationWireSegments (Z z)) :=
  UnaryFn.length (mem_FP_comp hZ pairSnd_mem_FP)

/-- The declared variable count is a unary polynomial-time number. -/
theorem orientationWireVariables_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => orientationWireVariables (Z z)) :=
  UnaryFn.length (mem_FP_comp (mem_FP_comp hZ pairFst_mem_FP) pairFst_mem_FP)

/-- The clause count comes from the delimited formula record. -/
theorem orientationWireClauses_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => orientationWireClauses (Z z)) :=
  cnfClauseCount_unary (wireFormula_mem_FP hZ)

/-- The literal count comes from the delimited formula record. -/
theorem orientationWireOccurrences_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => orientationWireOccurrences (Z z)) :=
  cnfLiteralCount_unary (wireFormula_mem_FP hZ)

/-- The variable label of a selected occurrence is polynomial-time in unary. -/
theorem orientationWireVar_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => orientationWireVar (Z z) (I z)) :=
  cnfLiteralVariable_unary (wireFormula_mem_FP hZ) hI

/-- The clause label of a selected occurrence is polynomial-time in unary. -/
theorem orientationWireClause_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => orientationWireClause (Z z) (I z)) :=
  cnfLiteralClause_unary (wireFormula_mem_FP hZ) hI

/-- The polarity of an occurrence is a polynomial-time test. -/
theorem orientationWireSign_fpPred {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    FPPred (fun z => orientationWireSign (Z z) (I z) = true) :=
  FPPred.of_flag (cnfLiteralSign_mem_FP (wireFormula_mem_FP hZ) hI)

/-- The count of occurrences of a selected variable is polynomial-time in unary. -/
theorem orientationWireVarCount_unary {Z : List Bool → List Bool} {V : List Bool → ℕ}
    (hZ : Z ∈ FP) (hV : UnaryFn V) :
    UnaryFn (fun z => orientationWireVarCount (Z z) (V z)) :=
  rawFibreCount_unary (orientationWireOccurrences_unary hZ) hV
    (orientationWireVar_unary (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.index)

/-- The arity of a selected clause is polynomial-time in unary. -/
theorem orientationWireClauseCount_unary {Z : List Bool → List Bool} {C : List Bool → ℕ}
    (hZ : Z ∈ FP) (hC : UnaryFn C) :
    UnaryFn (fun z => orientationWireClauseCount (Z z) (C z)) :=
  rawFibreCount_unary (orientationWireOccurrences_unary hZ) hC
    (orientationWireClause_unary (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.index)

/-- An occurrence's rank within its own variable fibre is polynomial-time in unary. -/
theorem orientationWireFibreRank_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => orientationWireFibreRank (Z z) (I z)) :=
  rawFibreCount_unary hI (orientationWireVar_unary hZ hI)
    (orientationWireVar_unary (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.index)

/-- The prefix of padded pair sizes is polynomial-time in unary. -/
theorem orientationWirePairOffset_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => orientationWirePairOffset (Z z) (I z)) :=
  paddedFibrePrefix_unary (orientationWireOccurrences_unary hZ) hI
    (orientationWireVar_unary (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.index)

/-- The total padded pair count is polynomial-time in unary. -/
theorem orientationWirePairs_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => orientationWirePairs (Z z)) :=
  orientationWirePairOffset_unary hZ (orientationWireVariables_unary hZ)

/-- The increasing number of an unused variable is a unary polynomial-time computation. -/
theorem orientationWireUnusedRank_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => orientationWireUnusedRank (Z z) (I z)) := by
  have hv := orientationWireVarCount_unary (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.index
  refine (hI.count (FPPred.eq hv (UnaryFn.const 0))).of_eq fun z => ?_
  simp only [orientationWireUnusedRank, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

/-- The total number of unused variables is polynomial-time in unary. -/
theorem orientationWireUnused_unary {Z : List Bool → List Bool} (hZ : Z ∈ FP) :
    UnaryFn (fun z => orientationWireUnused (Z z)) :=
  orientationWireUnusedRank_unary hZ (orientationWireVariables_unary hZ)

/-- The variable containing a requested pair index is found by a bounded prefix scan. -/
theorem orientationWirePairVar_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => orientationWirePairVar (Z z) (I z)) := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hL := orientationWirePairOffset_unary hZ' UnaryFn.index
  have hR := orientationWirePairOffset_unary hZ' (UnaryFn.index.add (UnaryFn.const 1))
  have hP := hI.comp pairFst_mem_FP
  have hselect := UnaryFn.ite ((FPPred.le hL hP).and (FPPred.lt hP hR))
    UnaryFn.index (UnaryFn.const 0)
  refine ((orientationWireVariables_unary hZ).sum hselect).of_eq fun z => ?_
  simp only [orientationWirePairVar, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

/-- Subtracting the selected variable's offset reads the local pair rank. -/
theorem orientationWirePairRank_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => orientationWirePairRank (Z z) (I z)) :=
  hI.sub (orientationWirePairOffset_unary hZ (orientationWirePairVar_unary hZ hI))

/-- Select an unused variable by its increasing ordinal in polynomial time. -/
theorem orientationWireUnusedVar_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => orientationWireUnusedVar (Z z) (I z)) := by
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hc := orientationWireVarCount_unary hZ' UnaryFn.index
  have hr := orientationWireUnusedRank_unary hZ' UnaryFn.index
  have hb := (FPPred.eq hc (UnaryFn.const 0)).and (FPPred.eq hr (hI.comp pairFst_mem_FP))
  have hselect := UnaryFn.ite hb UnaryFn.index (UnaryFn.const 0)
  refine ((orientationWireVariables_unary hZ).sum hselect).of_eq fun z => ?_
  simp only [orientationWireUnusedVar, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

/-- The successor pair in its cyclic variable block has a polynomial-time address. -/
theorem orientationWireNextPair_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => orientationWireNextPair (Z z) (I z)) := by
  have hv := orientationWirePairVar_unary hZ hI
  have hcount := (orientationWireVarCount_unary hZ hv).max (UnaryFn.const 1)
  have hrank := (orientationWirePairRank_unary hZ hI).add (UnaryFn.const 1)
  exact (orientationWirePairOffset_unary hZ hv).add (hrank.mod hcount)

/-- The variable-pair number of an occurrence is computed by offset plus fibre rank. -/
theorem orientationWireOccPair_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) :
    UnaryFn (fun z => orientationWireOccPair (Z z) (I z)) :=
  (orientationWirePairOffset_unary hZ (orientationWireVar_unary hZ hI)).add
    (orientationWireFibreRank_unary hZ hI)

end Permanents
