import SchubertSandwich.Permanents.ValiantSystems

/-!
# Existing entries after the next XOR attachment

Prepending two new bottom rows shifts every old row by two. On the old column block, the uniform
entry formula is unchanged after that shift, including the reversed order of earlier bottom rows.
-/

namespace Permanents

/-- The old matrix occupies the middle rows and original columns after one further attachment. -/
theorem xorSystemEntry_shift (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (row column : ℕ)
    (hrowLower : 2 ≤ row) (hrowUpper : row < vertices + 4 * gadgets + 2)
    (hcolumn : column < vertices + 4 * gadgets) :
    xorSystemEntry vertices (gadgets + 1) A source target row column =
      xorSystemEntry vertices gadgets A source target (row - 2) column := by
  have hbase : row - 2 - 2 * gadgets = row - 2 * (gadgets + 1) := by omega
  have htop : row - 2 - (2 * gadgets + vertices) =
      row - (2 * (gadgets + 1) + vertices) := by omega
  by_cases hbottom : row < 2 * (gadgets + 1)
  · have hold : row - 2 < 2 * gadgets := by omega
    by_cases hcol : column < vertices
    · simp [xorSystemEntry, hbottom, hold, hcol]
    · have hcolOld : (column - vertices) / 4 < gadgets := by omega
      have hcolNew : (column - vertices) / 4 < gadgets + 1 := by omega
      have hreverse : gadgets - row / 2 = gadgets - 1 - (row - 2) / 2 := by omega
      have hparity : (row - 2) % 2 = row % 2 := by omega
      simp [xorSystemEntry, hbottom, hold, hcol, hcolOld, hcolNew, hreverse, hparity]
  · have holdBottom : ¬row - 2 < 2 * gadgets := by omega
    by_cases hexternal : row < 2 * (gadgets + 1) + vertices
    · have holdExternal : row - 2 < 2 * gadgets + vertices := by omega
      by_cases hcol : column < vertices
      · simp [xorSystemEntry, hbottom, holdBottom, hexternal, holdExternal, hcol, hbase]
      · have hcolOld : (column - vertices) / 4 < gadgets := by omega
        have hcolNew : (column - vertices) / 4 < gadgets + 1 := by omega
        simp [xorSystemEntry, hbottom, holdBottom, hexternal, holdExternal, hcol, hbase,
          hcolOld, hcolNew]
    · have holdExternal : ¬row - 2 < 2 * gadgets + vertices := by omega
      have htopOld : (row - (2 * (gadgets + 1) + vertices)) / 2 < gadgets := by omega
      have htopNew : (row - (2 * (gadgets + 1) + vertices)) / 2 < gadgets + 1 := by omega
      by_cases hcol : column < vertices
      · simp [xorSystemEntry, hbottom, holdBottom, hexternal, holdExternal, htop, htopOld,
          htopNew, hcol]
      · have hcolOld : (column - vertices) / 4 < gadgets := by omega
        have hcolNew : (column - vertices) / 4 < gadgets + 1 := by omega
        simp [xorSystemEntry, hbottom, holdBottom, hexternal, holdExternal, htop, htopOld,
          htopNew, hcol, hcolOld, hcolNew]

end Permanents
