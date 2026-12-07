import SchubertSandwich.Permanents.CountingCookLevinInputEval

/-!
# Fixed prefixes and free suffix cells

Appending a witness changes only its declared input-tape cells. Before that segment the fixed
prefix is unchanged, and after it both equal-length suffixes are followed by blank cells.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- Work and output tape start symbols do not depend on the input word. -/
theorem initCellSym_noninput (first second : List Bool) {tape position : ℕ} (htape : tape ≠ 0) :
    initCellSym first tape position = initCellSym second tape position := by
  simp [initCellSym, htape]

/-- Appending any suffix preserves each fixed-prefix cell, including the start marker. -/
theorem initCellSym_prefix (fixedPrefix first second : List Bool) {position : ℕ}
    (hposition : position ≤ fixedPrefix.length) :
    initCellSym (fixedPrefix ++ first) 0 position =
      initCellSym (fixedPrefix ++ second) 0 position := by
  by_cases hzero : position = 0
  · simp [initCellSym, hzero]
  · have hindex : position - 1 < (fixedPrefix.map Γ.ofBool).length := by simp; omega
    simp only [initCellSym, hzero, ↓reduceIte, List.map_append]
    rw [List.getElem?_append_left hindex, List.getElem?_append_left hindex]

/-- Equal-length suffixes leave every following start cell blank. -/
theorem initCellSym_after (fixedPrefix first second : List Bool)
    (hlength : first.length = second.length) {position : ℕ}
    (hposition : fixedPrefix.length + first.length < position) :
    initCellSym (fixedPrefix ++ first) 0 position =
      initCellSym (fixedPrefix ++ second) 0 position := by
  have hzero : position ≠ 0 := by omega
  simp only [initCellSym, hzero, ↓reduceIte]
  rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

/-- Each witness bit appears at its exact one-based input-tape position. -/
theorem initCellSym_witness (fixedPrefix bits : List Bool) (index : Fin bits.length) :
    initCellSym (fixedPrefix ++ bits) 0 (fixedPrefix.length + index.val + 1) =
      Γ.ofBool bits[index.val] := by
  have hzero : fixedPrefix.length + index.val + 1 ≠ 0 := by omega
  simp only [initCellSym, hzero, ↓reduceIte, List.map_append]
  rw [List.getElem?_append_right (by simp)]
  have hindex : fixedPrefix.length + index.val + 1 - 1 -
      (fixedPrefix.map Γ.ofBool).length = index.val := by simp
  rw [hindex, List.getElem?_map, List.getElem?_eq_getElem index.isLt]
  rfl

/-- Outside the witness mask, equal-length suffixes have identical initial symbols. -/
theorem initCellSym_outside_witness (fixedPrefix first second : List Bool)
    (hlength : first.length = second.length) {tape position : ℕ}
    (hmask : ¬witnessInputPosition fixedPrefix.length first.length tape position) :
    initCellSym (fixedPrefix ++ first) tape position =
      initCellSym (fixedPrefix ++ second) tape position := by
  by_cases htape : tape = 0
  · subst tape
    by_cases hprefix : position ≤ fixedPrefix.length
    · exact initCellSym_prefix fixedPrefix first second hprefix
    · have hafter : fixedPrefix.length + first.length < position := by
        simp only [witnessInputPosition, true_and] at hmask
        omega
      exact initCellSym_after fixedPrefix first second hlength hafter
  · exact initCellSym_noninput _ _ htape

end Permanents
