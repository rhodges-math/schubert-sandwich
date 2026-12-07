import SchubertSandwich.Permanents.ValiantSystemShift
import SchubertSandwich.Permanents.ValiantSystemBoundary
import SchubertSandwich.Permanents.ValiantSystemColumns
import SchubertSandwich.Permanents.ValiantGluing

/-!
# One more XOR attachment in the uniform matrix

The uniform entry formula consists of the new bottom rows, the shifted old matrix, and the new
top rows. Its new columns connect only to the declared targets, giving the same matrix as
  attachment.
-/

namespace Permanents

/-- The next uniform system entry is the corresponding entry of one explicit XOR attachment. -/
theorem xorSystemEntry_succ (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ)
    (hsource : ∀ p < 2, source gadgets p < vertices)
    (htarget : ∀ p < 2, target gadgets p < vertices) (row column : ℕ)
    (hrow : row < vertices + 4 * (gadgets + 1))
    (hcolumn : column < vertices + 4 * (gadgets + 1)) :
    xorSystemEntry vertices (gadgets + 1) A source target row column =
      xorGluingMatrix (xorSystemMatrix vertices gadgets A source target)
        (fun p => ⟨source gadgets p.val, by have h := hsource p.val p.isLt; omega⟩)
        (fun p => ⟨2 * gadgets + target gadgets p.val,
          by have h := htarget p.val p.isLt; omega⟩)
        ⟨row, by omega⟩ ⟨column, by omega⟩ := by
  dsimp only [xorGluingMatrix, xorSystemMatrix]
  simp only [Fin.ext_iff]
  by_cases hbottom : row < 2
  · have h := xorSystemEntry_newBottom vertices gadgets A source target ⟨row, hbottom⟩
      column hcolumn
    rw [h]
    by_cases hold : column < vertices + 4 * gadgets
    · simp only [dite_eq_left hbottom, dite_eq_left hold]
    · simp only [dite_eq_left hbottom, dite_eq_right hold]
      congr 1
      apply Fin.ext
      dsimp only
      omega
  · by_cases hmiddle : row < vertices + 4 * gadgets + 2
    · by_cases hold : column < vertices + 4 * gadgets
      · simp only [dite_eq_right hbottom, dite_eq_left hmiddle, dite_eq_left hold]
        exact xorSystemEntry_shift vertices gadgets A source target row column
          (by omega) hmiddle hold
      · let port : Fin 4 := ⟨column - (vertices + 4 * gadgets), by omega⟩
        have hcolumnEq : vertices + 4 * gadgets + port.val = column := by dsimp [port]; omega
        have h := xorSystemEntry_newColumn vertices gadgets A source target row port
          (by omega) hmiddle htarget
        rw [hcolumnEq] at h
        simp only [dite_eq_right hbottom, dite_eq_left hmiddle, dite_eq_right hold]
        have hport : port.val < 2 ↔ column < vertices + 4 * gadgets + 2 := by dsimp [port]; omega
        simp only [hport, port] at h
        convert h using 1; rfl
    · let port : Fin 2 := ⟨row - (vertices + 4 * gadgets + 2), by omega⟩
      have hrowEq : vertices + 4 * gadgets + 2 + port.val = row := by dsimp [port]; omega
      have h := xorSystemEntry_newTop vertices gadgets A source target port column hcolumn
      rw [hrowEq] at h
      simp only [dite_eq_right hbottom, dite_eq_right hmiddle]
      by_cases hbase : column < vertices
      · have hold : column < vertices + 4 * gadgets := by omega
        simpa only [ite_eq_left hbase, dite_eq_left hold, port] using h
      · by_cases hold : column < vertices + 4 * gadgets
        · have hne : column ≠ source gadgets port.val := by
            have hs := hsource port.val port.isLt
            omega
          simpa only [ite_eq_right hbase, dite_eq_left hold, ite_eq_right hne, port] using h
        · simp only [dite_eq_right hold]
          simp only [ite_eq_right hbase, dite_eq_right hold, port] at h
          convert h using 1; rfl

end Permanents
