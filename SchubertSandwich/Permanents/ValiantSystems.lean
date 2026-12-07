import SchubertSandwich.Permanents.ValiantXor

/-!
# A uniform matrix for a family of XOR attachments

The bottom row pairs occur in reverse attachment order, while the top pairs and four-column
blocks retain attachment order. External rows lie between the two groups and external columns
come first, giving an entry formula with only bounded arithmetic and metadata lookups.
-/

namespace Permanents

/-- The total natural-coordinate entry of a family of four-vertex XOR attachments. -/
def xorSystemEntry (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (row column : ℕ) : ℤ :=
  if row < 2 * gadgets then
    if column < vertices then 0 else
      if (column - vertices) / 4 < gadgets ∧
          gadgets - 1 - row / 2 = (column - vertices) / 4 then
        xorPortMatrix ⟨2 + row % 2, by omega⟩ ⟨(column - vertices) % 4, by omega⟩
      else 0
  else if row < 2 * gadgets + vertices then
    if column < vertices then A (row - 2 * gadgets) column else
      if (column - vertices) / 4 < gadgets ∧ (column - vertices) % 4 < 2 then
        if row - 2 * gadgets = target ((column - vertices) / 4) ((column - vertices) % 4)
          then 1 else 0
      else 0
  else
    if (row - (2 * gadgets + vertices)) / 2 < gadgets then
      if column < vertices then
        if column = source ((row - (2 * gadgets + vertices)) / 2)
            ((row - (2 * gadgets + vertices)) % 2) then 1 else 0
      else if (column - vertices) / 4 < gadgets ∧
          (row - (2 * gadgets + vertices)) / 2 = (column - vertices) / 4 then
        xorPortMatrix ⟨(row - (2 * gadgets + vertices)) % 2, by omega⟩
          ⟨(column - vertices) % 4, by omega⟩
      else 0
    else 0

/-- The square matrix obtained from the uniform entry formula on its declared finite box. -/
def xorSystemMatrix (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) :
    Matrix (Fin (vertices + 4 * gadgets)) (Fin (vertices + 4 * gadgets)) ℤ :=
  fun row column => xorSystemEntry vertices gadgets A source target row.val column.val

/-- Without any attachment the external matrix is unchanged. -/
theorem xorSystemMatrix_zero (vertices : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) :
    xorSystemMatrix vertices 0 A source target =
      (fun row column : Fin vertices => A row.val column.val) := by
  funext row column
  simp [xorSystemMatrix, xorSystemEntry]

/-- The attachment entries introduce no magnitude larger than one or the original entry bound. -/
theorem xorSystemEntry_abs_le (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (bound : ℤ) (hbound : 1 ≤ bound)
    (hA : ∀ row < vertices, ∀ column < vertices, |A row column| ≤ bound) (row column : ℕ) :
    |xorSystemEntry vertices gadgets A source target row column| ≤ bound := by
  unfold xorSystemEntry
  split_ifs <;> first
  | exact (xorPortMatrix_abs_le _ _).trans hbound
  | exact hA _ (by omega) _ (by omega)
  | (norm_num; omega)

end Permanents
