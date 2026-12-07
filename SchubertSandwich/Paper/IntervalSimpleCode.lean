import SchubertSandwich.Paper.IntervalPositionCode
import SchubertSandwich.Paper.NonadjacentCharacterization

/-! # Polynomial-time middle permutation at separated cuts -/

namespace Sandwich

open Complexity Encodings LinearProgramming Permanents IntervalEndpoints
open Schubert.FinPermutation

/-- The last position before the closing phase of a specified column. -/
def intervalCutIndex (code : List Bool) (column : ℕ) : ℕ :=
  intervalPrefixCount code ((4 * column + 2) * matrixOrder code) - 1

private theorem intervalCutIndex_unary {Z : List Bool → List Bool} {I : List Bool → ℕ}
    (hZ : Z ∈ FP) (hI : UnaryFn I) : UnaryFn (fun z => intervalCutIndex (Z z) (I z)) := by
  have ht := (((UnaryFn.const 4).mul hI).add (UnaryFn.const 2)).mul
    (matrixOrder_unary.comp hZ)
  exact (intervalPrefixCount_unary hZ ht).sub (UnaryFn.const 1)

private theorem intervalCutIndex_eq_cut (code : List Bool)
    (hnonempty : ∀ i, ∃ j, matrixEntries code (matrixOrder code) i j = true)
    (column : Fin (matrixOrder code)) :
    intervalCutIndex code column.val =
      ((intervalEndpoints (matrixEntries code (matrixOrder code)) hnonempty).cut column).val := by
  rw [intervalCutIndex, intervalPrefixCount_eq_eventsBefore code hnonempty]
  rfl

private def touchedByCut (code : List Bool) (position column : ℕ) : Prop :=
  position = intervalCutIndex code column ∨ position = intervalCutIndex code column + 1

private instance (code : List Bool) (position column : ℕ) :
    Decidable (touchedByCut code position column) := by
  unfold touchedByCut
  infer_instance

private def cutAtPosition (code : List Bool) (position : ℕ) : ℕ :=
  firstIdx (touchedByCut code position) (matrixOrder code)

private theorem cutAtPosition_unary {Z : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) : UnaryFn (fun z => cutAtPosition (Z z) (P z)) := by
  have hcut := intervalCutIndex_unary (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.index
  have hpos := hP.comp pairFst_mem_FP
  apply UnaryFn.firstIdx_of_iff (matrixOrder_unary.comp hZ)
    ((FPPred.eq hpos hcut).or (FPPred.eq hpos (hcut.add (UnaryFn.const 1))))
  intro z j _
  simp only [touchedByCut, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The middle permutation exchanges neighboring positions across every cut. -/
def intervalSimpleValue (code : List Bool) (position : ℕ) : ℕ :=
  let column := cutAtPosition code position
  if column < matrixOrder code then
    if position = intervalCutIndex code column then position + 1 else position - 1
  else position

/-- The middle permutation's entry is polynomial-time in the input and position. -/
theorem intervalSimpleValue_unary {Z : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) : UnaryFn (fun z => intervalSimpleValue (Z z) (P z)) := by
  have hj := cutAtPosition_unary hZ hP
  exact UnaryFn.ite (FPPred.lt hj (matrixOrder_unary.comp hZ))
    (UnaryFn.ite (FPPred.eq hP (intervalCutIndex_unary hZ hj))
      (hP.add (UnaryFn.const 1)) (hP.sub (UnaryFn.const 1))) hP

/-- The encoded middle permutation has the prescribed ordered simple product. -/
theorem intervalSimpleValue_eq_simpleFactor (code : List Bool)
    (hnonempty : ∀ i, ∃ j, matrixEntries code (matrixOrder code) i j = true)
    (position : Fin (4 * matrixOrder code)) :
    intervalSimpleValue code position.val =
      ((intervalEndpoints (matrixEntries code (matrixOrder code)) hnonempty).simpleFactor
        position).val := by
  let k := matrixOrder code
  let ends := intervalEndpoints (matrixEntries code k) hnonempty
  let cuts := List.ofFn ends.cut
  let j := cutAtPosition code position.val
  have hcuts : cuts.Pairwise (fun i j => i.val + 1 < j.val) := by
    apply List.pairwise_iff_getElem.mpr
    intro a b ha hb hab
    simp only [cuts, List.getElem_ofFn]
    exact ends.cut_separated hab
  change (if j < k then
    if position.val = intervalCutIndex code j then position.val + 1 else position.val - 1
    else position.val) = (((cuts.map simpleCutSwap).prod) position).val
  by_cases hj : j < k
  · let column : Fin k := ⟨j, hj⟩
    let left := adjacentPositionOfIndex (ends.cut column)
    have hidx := intervalCutIndex_eq_cut code hnonempty column
    have hmem : ends.cut column ∈ cuts := List.mem_ofFn.mpr ⟨column, rfl⟩
    have hfound : touchedByCut code position.val j := firstIdx_spec hj
    unfold touchedByCut at hfound
    change intervalCutIndex code j = (ends.cut column).val at hidx
    rw [hidx] at hfound
    have happly := nonadjacentProduct_apply_member hcuts hmem position hfound
    rw [ite_eq_left hj, hidx, happly]
    have hleft : left.left.val = (ends.cut column).val := rfl
    rcases hfound with h | h
    · have hpos : position = left.left := Fin.ext h
      rw [ite_eq_left h, hpos]
      change left.left.val + 1 = (Equiv.swap left.left left.right left.left).val
      rw [Equiv.swap_apply_left]
      rfl
    · have hneg : position.val ≠ (ends.cut column).val := by omega
      have hpos : position = left.right := Fin.ext h
      rw [ite_eq_right hneg, hpos]
      change left.right.val - 1 = (Equiv.swap left.left left.right left.right).val
      rw [Equiv.swap_apply_right, AdjacentPosition.right_val, Nat.add_sub_cancel]
  · rw [ite_eq_right hj, nonadjacentProduct_apply_untouched cuts position]
    intro cut hmem
    obtain ⟨column, rfl⟩ := List.mem_ofFn.mp hmem
    have hidx := intervalCutIndex_eq_cut code hnonempty column
    have hnone : ¬ touchedByCut code position.val column.val :=
      fun h => hj (firstIdx_lt_iff.mpr ⟨column.val, column.isLt, h⟩)
    unfold touchedByCut at hnone
    rw [hidx] at hnone
    exact not_or.mp hnone

end Sandwich
