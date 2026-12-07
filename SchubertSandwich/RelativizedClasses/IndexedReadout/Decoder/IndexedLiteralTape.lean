import SchubertSandwich.RelativizedClasses.IndexedParallel

/-! # Read-only tapes with indexed literal suppliers

The literal block can be accessed by its binary address. Its length is passed with the compact
metadata. The virtual input head is the only datum needed to distinguish a header cell, a
literal cell, and the blank tail.
-/

namespace RelativizedClasses

open Complexity

/-- The bit of the compact header or the literal block, with blank padding. -/
def indexedLiteralCells (header : List Bool) {length : ℕ} (literal : Fin length → Bool) :
    ℕ → Γ
  | 0 => Γ.start
  | index + 1 =>
    if hheader : index < header.length then
      Γ.ofBool header[index]
    else if hliteral : index - header.length < length then
      Γ.ofBool (literal ⟨index - header.length, hliteral⟩)
    else Γ.blank

/-- Indexed reads agree with the read-only tape initialized on the full bitstring. -/
theorem indexedLiteralCells_eq (header : List Bool) {length : ℕ}
    (literal : Fin length → Bool) :
    indexedLiteralCells header literal =
      (Tape.init ((header ++ List.ofFn literal).map Γ.ofBool)).cells := by
  funext position
  cases position with
  | zero => simp [indexedLiteralCells]
  | succ index =>
    by_cases hp : index < header.length
    · have hfull : index < (header ++ List.ofFn literal).length := by
        simp only [List.length_append, List.length_ofFn]; omega
      rw [Tape.init_ofBool_cells_lt _ _ hfull, List.getElem_append_left hp]
      simp [indexedLiteralCells, hp]
    · by_cases hl : index - header.length < length
      · have hfull : index < (header ++ List.ofFn literal).length := by
          simp only [List.length_append, List.length_ofFn]; omega
        rw [Tape.init_ofBool_cells_lt _ _ hfull, List.getElem_append_right (by omega),
          List.getElem_ofFn]
        simp [indexedLiteralCells, hp, hl]
      · have hfull : (header ++ List.ofFn literal).length ≤ index := by
          simp only [List.length_append, List.length_ofFn]; omega
        rw [Tape.init_ofBool_cells_ge _ _ hfull]
        simp [indexedLiteralCells, hp, hl]

end RelativizedClasses
