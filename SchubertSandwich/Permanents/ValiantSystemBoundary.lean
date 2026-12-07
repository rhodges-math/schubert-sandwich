import SchubertSandwich.Permanents.ValiantSystems

/-!
# Boundary rows of the next XOR attachment

The first two rows belong to the newest signed bottom block. The final two rows belong to its
ports, whose only external entries are their declared source edges.
-/

namespace Permanents

/-- The new bottom rows vanish on all old columns and keep the signed four-column port block. -/
theorem xorSystemEntry_newBottom (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (bottom : Fin 2) (column : ℕ)
    (hcolumn : column < vertices + 4 * (gadgets + 1)) :
    xorSystemEntry vertices (gadgets + 1) A source target bottom.val column =
      if h : column < vertices + 4 * gadgets then 0 else
        xorPortMatrix ⟨2 + bottom.val, by omega⟩
          ⟨column - (vertices + 4 * gadgets), by omega⟩ := by
  have hbottom : bottom.val < 2 * (gadgets + 1) := by omega
  have hdiv : bottom.val / 2 = 0 := Nat.div_eq_of_lt bottom.isLt
  have hmod : bottom.val % 2 = bottom.val := Nat.mod_eq_of_lt bottom.isLt
  by_cases hold : column < vertices + 4 * gadgets
  · by_cases hbase : column < vertices
    · simp [xorSystemEntry, hbottom, hbase, hold]
    · have hblock : (column - vertices) / 4 < gadgets := by omega
      have hblockNew : (column - vertices) / 4 < gadgets + 1 := by omega
      have hne : gadgets ≠ (column - vertices) / 4 := by omega
      simp [xorSystemEntry, hbottom, hdiv, hbase, hold, hblockNew, hne]
  · have hbase : ¬column < vertices := by omega
    have hblock : (column - vertices) / 4 = gadgets := by omega
    have hremainder : (column - vertices) % 4 = column - (vertices + 4 * gadgets) := by omega
    simp [xorSystemEntry, hbottom, hdiv, hmod, hbase, hold, hblock, hremainder]

/-- The new top rows have their source entries and their own four gadget columns only. -/
theorem xorSystemEntry_newTop (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (port : Fin 2) (column : ℕ)
    (hcolumn : column < vertices + 4 * (gadgets + 1)) :
    xorSystemEntry vertices (gadgets + 1) A source target
        (vertices + 4 * gadgets + 2 + port.val) column =
      if column < vertices then
        if column = source gadgets port.val then 1 else 0
      else if h : column < vertices + 4 * gadgets then 0 else
        xorPortMatrix (Fin.castAdd 2 port)
          ⟨column - (vertices + 4 * gadgets), by omega⟩ := by
  have hbottom : ¬vertices + 4 * gadgets + 2 + port.val < 2 * (gadgets + 1) := by omega
  have hexternal : ¬vertices + 4 * gadgets + 2 + port.val <
      2 * (gadgets + 1) + vertices := by omega
  have hblock : (vertices + 4 * gadgets + 2 + port.val -
      (2 * (gadgets + 1) + vertices)) / 2 = gadgets := by omega
  have hport : (vertices + 4 * gadgets + 2 + port.val -
      (2 * (gadgets + 1) + vertices)) % 2 = port.val := by omega
  by_cases hbase : column < vertices
  · simp [xorSystemEntry, hbottom, hexternal, hblock, hport, hbase]
  · by_cases hold : column < vertices + 4 * gadgets
    · have hcolBlock : (column - vertices) / 4 < gadgets := by omega
      have hcolNew : (column - vertices) / 4 < gadgets + 1 := by omega
      have hne : gadgets ≠ (column - vertices) / 4 := by omega
      simp [xorSystemEntry, hbottom, hexternal, hblock, hbase, hold, hcolNew, hne]
    · have hcolBlock : (column - vertices) / 4 = gadgets := by omega
      have hremainder : (column - vertices) % 4 =
          column - (vertices + 4 * gadgets) := by omega
      simp [xorSystemEntry, hbottom, hexternal, hblock, hport, hbase, hold,
        hcolBlock, hremainder]
      rfl

end Permanents
