import SchubertSandwich.Permanents.MatrixCNFInputs
import SchubertSandwich.Permanents.MatrixCNFEncode
import SchubertSandwich.Permanents.CountingCookLevinEncoding
import Mathlib.Data.List.FinRange

/-! # The polynomial-time matrix matching formula

Read the variables incident to each row or column. The positive disjunction ranges over
its incident labels, and the exclusion clauses range over ordered pairs of those labels.
-/

namespace Permanents

open Complexity Complexity.SAT Complexity.SAT.Tableau LinearProgramming

private def incidentLabel (code : List Bool) (column : Bool) (i v : ℕ) : Prop :=
  let p := matrixVariablePosition code v
  (if column then p % matrixOrder code else p / matrixOrder code) = i

private instance (code : List Bool) (column : Bool) (i v : ℕ) :
    Decidable (incidentLabel code column i v) := inferInstanceAs (Decidable (_ = _))

private theorem incidentLabel_fpPred {Z : List Bool → List Bool} {I V : List Bool → ℕ}
    (column : Bool) (hZ : Z ∈ FP) (hI : UnaryFn I) (hV : UnaryFn V) :
    FPPred (fun z => incidentLabel (Z z) column (I z) (V z)) := by
  have hp := matrixVariablePosition_unary hZ hV
  have hn := matrixOrder_unary.comp hZ
  cases column
  · exact FPPred.eq (hp.div hn) hI
  · exact FPPred.eq (hp.mod hn) hI

private def incidentLabels (code : List Bool) (column : Bool) (i : ℕ) : List ℕ :=
  (List.range (matrixEdgeCount code)).filter (fun v => decide (incidentLabel code column i v))

private theorem finRange_values (n : ℕ) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp only [List.length_map, List.length_finRange, List.length_range]
  · intro i _ _
    simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.val_cast]

private theorem incidentLabels_code {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool)
    (column : Bool) (i : Fin n) :
    incidentLabels (matrixCode A) column i.val = matrixIncidentVariables A column i := by
  have hcount : matrixEdgeCount (matrixCode A) = edgeCount A := by
    rw [matrixEdgeCount_eq, matrixOrder_matrixCode, matrixEntries_matrixCode]
  rw [incidentLabels, hcount, ← finRange_values, List.filter_map]
  unfold matrixIncidentVariables
  congr 1
  apply List.filter_congr
  intro v _
  let e := (matrixVariableEquiv A).symm v
  have hv : v = matrixVariableEquiv A e := (Equiv.apply_symm_apply _ _).symm
  rw [Function.comp_apply, hv, Equiv.symm_apply_apply]
  simp only [incidentLabel, matrixOrder_matrixCode, matrixVariablePosition_code]
  have he := Equiv.symm_apply_apply finProdFinEquiv e.val
  have hrow : (finProdFinEquiv e.val).val / n = e.val.1.val :=
    congrArg (fun p : Fin n × Fin n => p.1.val) he
  have hcol : (finProdFinEquiv e.val).val % n = e.val.2.val :=
    congrArg (fun p : Fin n × Fin n => p.2.val) he
  cases column
  · change decide ((finProdFinEquiv e.val).val / n = i.val) = decide (e.val.1 = i)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, hrow, Fin.ext_iff]
  · change decide ((finProdFinEquiv e.val).val % n = i.val) = decide (e.val.2 = i)
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, hcol, Fin.ext_iff]

private def exclusions (i j : ℕ) : Clause := [⟨false, i⟩, ⟨false, j⟩]

private theorem map_filter_flatMap {α β : Type*} (xs : List α) (p : α → Prop)
    [DecidablePred p] (f : α → β) :
    (xs.filter fun a => decide (p a)).map f = xs.flatMap (fun a => if p a then [f a] else []) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    by_cases hx : p x <;> simp [hx, ih]

private theorem flatMap_filter_cases {α β : Type*} (xs : List α) (p : α → Prop)
    [DecidablePred p] (f : α → List β) :
    (xs.filter fun a => decide (p a)).flatMap f =
      xs.flatMap (fun a => if p a then f a else []) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    by_cases ha : p a <;> simp [ha, ih]

private theorem atMostOne_filtered (xs : List ℕ) (p : ℕ → Prop) [DecidablePred p]
    (hsorted : xs.Pairwise (· < ·)) :
    atMostOne (xs.filter fun a => decide (p a)) =
      xs.flatMap (fun i => if p i then xs.flatMap
        (fun j => if i < j ∧ p j then [exclusions i j] else []) else []) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨hxlt, hrest⟩ := List.pairwise_cons.mp hsorted
    rw [List.flatMap_cons]
    have tailEq : rest.flatMap (fun i => if p i then (x :: rest).flatMap
        (fun j => if i < j ∧ p j then [exclusions i j] else []) else []) =
        rest.flatMap (fun i => if p i then rest.flatMap
          (fun j => if i < j ∧ p j then [exclusions i j] else []) else []) := by
      apply List.flatMap_congr
      intro i hi
      have hn : ¬ (i < x ∧ p x) := fun hp => (not_lt_of_ge (hxlt i hi).le) hp.1
      simp only [List.flatMap_cons, ite_eq_right hn, List.nil_append]
    rw [tailEq, ← ih hrest]
    by_cases hx : p x
    · have firstEq : (x :: rest).flatMap
          (fun j => if x < j ∧ p j then [exclusions x j] else []) =
          (rest.filter fun j => decide (p j)).map (exclusions x) := by
        simp only [List.flatMap_cons, lt_self_iff_false, false_and, ite_false,
          List.nil_append, map_filter_flatMap]
        apply List.flatMap_congr
        intro j hj
        simp only [hxlt j hj, true_and]
      rw [ite_eq_left hx, firstEq]
      simp [hx, atMostOne, exclusions]
    · simp [hx]

private theorem incidentFormula_fp {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (column : Bool) (hZ : Z ∈ FP) (hI : UnaryFn I) :
    (fun z => CNF.encode (exactlyOne (incidentLabels (Z z) column (I z)))) ∈ FP := by
  have hN := matrixEdgeCount_unary hZ
  have hp := incidentLabel_fpPred column (mem_FP_comp pairFst_mem_FP hZ)
    (hI.comp pairFst_mem_FP) UnaryFn.index
  have hp' := incidentLabel_fpPred column
    (mem_FP_comp ctx₂_mem_FP hZ) (hI.comp ctx₂_mem_FP) UnaryFn.index
  have hi := UnaryFn.index.comp pairFst_mem_FP
  have hpair := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (LiteralFn.mkIndex false hi).encode
      (LiteralFn.mkIndex false UnaryFn.index).encode)
    (constFn_mem_FP [true, false])
  let pairWire (i j : ℕ) :=
    Clause.encode [⟨false, i⟩] ++ Clause.encode [⟨false, j⟩] ++ [true, false]
  let sub (z : List Bool) (i : ℕ) :=
    (List.range (matrixEdgeCount (Z z))).flatMap fun j =>
      if i < j ∧ incidentLabel (Z z) column (I z) j then pairWire i j else []
  have hsub := flatMap_range_mem_FP'
    (e := fun q j => if (pairSnd q).length < j ∧ incidentLabel (Z (pairFst q))
      column (I (pairFst q)) j then pairWire (pairSnd q).length j else [])
    (hN.comp pairFst_mem_FP)
    (FPPred.ite_mem_FP ((FPPred.lt hi UnaryFn.index).and hp') hpair (constFn_mem_FP []))
  have hpairs := flatMap_range_mem_FP'
    (e := fun z i => if incidentLabel (Z z) column (I z) i then sub z i else [])
    hN (FPPred.ite_mem_FP hp hsub (constFn_mem_FP []))
  have hpositives := flatMap_range_mem_FP'
    (e := fun z i => if incidentLabel (Z z) column (I z) i then
      Clause.encode [⟨true, i⟩] else []) hN
    (FPPred.ite_mem_FP hp (LiteralFn.mkIndex true UnaryFn.index).encode (constFn_mem_FP []))
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP hpositives (constFn_mem_FP [true, false])) hpairs) fun z => ?_
  rw [exactlyOne, CNF.encode_cons, atLeastOne, clauseEncode_map]
  simp only [incidentLabels, flatMap_filter_cases,
    atMostOne_filtered _ _ List.pairwise_lt_range, cnfEncode_flatMap]
  congr 1
  apply List.flatMap_congr
  intro i _
  split
  · simp only [sub, cnfEncode_flatMap]
    apply List.flatMap_congr
    intro j _
    split
    · simp [pairWire, exclusions, CNF.encode_cons, Clause.encode_cons, List.append_assoc]
    · rfl
  · rfl

private def scannedMatchingCNF (code : List Bool) : CNF :=
  ((List.range (matrixOrder code)).flatMap fun i => exactlyOne (incidentLabels code false i)) ++
    ((List.range (matrixOrder code)).flatMap fun i => exactlyOne (incidentLabels code true i))

/-- Encode the row and column constraints over the true-entry variables of the input. -/
def matrixMatchingCode (code : List Bool) : List Bool :=
  boundedCNFCode (matrixEdgeCount code) (scannedMatchingCNF code)

/-- Encoding the row and column constraints is polynomial-time. -/
theorem matrixMatchingCode_mem_FP : matrixMatchingCode ∈ FP := by
  have row := flatMap_range_mem_FP'
    (e := fun z i => CNF.encode (exactlyOne (incidentLabels z false i))) matrixOrder_unary
    (incidentFormula_fp false pairFst_mem_FP UnaryFn.index)
  have col := flatMap_range_mem_FP'
    (e := fun z i => CNF.encode (exactlyOne (incidentLabels z true i))) matrixOrder_unary
    (incidentFormula_fp true pairFst_mem_FP UnaryFn.index)
  refine mem_FP_of_eq (mem_FP_pair (matrixEdgeCount_unary id_mem_FP).mem_FP
    (Cobham.appendFn_mem_FP row col)) fun z => ?_
  simp only [matrixMatchingCode, boundedCNFCode, scannedMatchingCNF, CNF.encode_append,
    cnfEncode_flatMap, id_eq]

/-- On a canonical square input the wire is exactly the mathematical matching formula. -/
theorem matrixMatchingCode_matrixCode {n : ℕ} (A : Matrix (Fin n) (Fin n) Bool) :
    matrixMatchingCode (matrixCode A) = boundedCNFCode (edgeCount A) (matrixMatchingCNF A) := by
  have hcount : matrixEdgeCount (matrixCode A) = edgeCount A := by
    rw [matrixEdgeCount_eq, matrixOrder_matrixCode, matrixEntries_matrixCode]
  rw [matrixMatchingCode, hcount]
  congr 1
  simp only [scannedMatchingCNF, matrixMatchingCNF, matrixOrder_matrixCode,
    ← finRange_values, List.flatMap_map, incidentLabels_code]

end Permanents
