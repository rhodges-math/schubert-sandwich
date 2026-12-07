import SchubertSandwich.Permanents.ValiantSystems

/-!
# New XOR columns on the old row block

The newest gadget has outgoing port entries only in its declared external target rows. Every
older bottom or top row has zero entries in the four new columns.
-/

namespace Permanents

/-- The new columns connect the old row block only to the two declared targets. -/
theorem xorSystemEntry_newColumn (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (row : ℕ) (port : Fin 4)
    (hrowLower : 2 ≤ row) (hrowUpper : row < vertices + 4 * gadgets + 2)
    (htarget : ∀ p < 2, target gadgets p < vertices) :
    xorSystemEntry vertices (gadgets + 1) A source target row
        (vertices + 4 * gadgets + port.val) =
      if port.val < 2 then
        if row - 2 = 2 * gadgets + target gadgets port.val then 1 else 0
      else 0 := by
  have hbase : ¬vertices + 4 * gadgets + port.val < vertices := by omega
  have hblock : (vertices + 4 * gadgets + port.val - vertices) / 4 = gadgets := by omega
  have hremainder : (vertices + 4 * gadgets + port.val - vertices) % 4 = port.val := by omega
  by_cases hbottom : row < 2 * (gadgets + 1)
  · have hne : gadgets - row / 2 ≠ gadgets := by omega
    have hrow : row - 2 ≠ 2 * gadgets + target gadgets port.val := by omega
    simp [xorSystemEntry, hbottom, hbase, hblock, hne, hrow]
  · by_cases hexternal : row < 2 * (gadgets + 1) + vertices
    · have hrow : row - 2 * (gadgets + 1) = target gadgets port.val ↔
          row - 2 = 2 * gadgets + target gadgets port.val := by omega
      simp [xorSystemEntry, hbottom, hexternal, hbase, hblock, hremainder, hrow]
    · have hne : (row - (2 * (gadgets + 1) + vertices)) / 2 ≠ gadgets := by omega
      by_cases hport : port.val < 2
      · have hrow : row - 2 ≠ 2 * gadgets + target gadgets port.val := by
          have h := htarget port.val hport
          omega
        simp [xorSystemEntry, hbottom, hexternal, hbase, hblock, hne, hport, hrow]
      · simp [xorSystemEntry, hbottom, hexternal, hbase, hblock, hne, hport]

end Permanents
