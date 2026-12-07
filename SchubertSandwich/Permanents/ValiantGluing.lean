import SchubertSandwich.Permanents.ValiantXorRows

/-!
# The XOR block attached to two external edges

Columns list the external vertices followed by four gadget vertices. Rows put the two signed
bottom rows first, then the external vertices, then the two port rows; this fixed order exposes
the cancellation without changing the underlying bipartite matching weights.
-/

namespace Permanents

/-- Insert the four signed XOR vertices between two external sources and their targets. -/
def xorGluingMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) : Matrix (Fin (n + 4)) (Fin (n + 4)) ℤ := fun i j =>
  if hbottom : i.val < 2 then
    if hcol : j.val < n then 0 else
      xorPortMatrix ⟨i.val + 2, by omega⟩ ⟨j.val - n, by omega⟩
  else if hexternal : i.val < n + 2 then
    if hcol : j.val < n then A ⟨i.val - 2, by omega⟩ ⟨j.val, hcol⟩
    else if hport : j.val < n + 2 then
      if (⟨i.val - 2, by omega⟩ : Fin n) = target ⟨j.val - n, by omega⟩ then 1 else 0
    else 0
  else
    if hcol : j.val < n then
      if (⟨j.val, hcol⟩ : Fin n) = source ⟨i.val - (n + 2), by omega⟩ then 1 else 0
    else xorPortMatrix ⟨i.val - (n + 2), by omega⟩ ⟨j.val - n, by omega⟩

/-- The signed bottom rows have no external-column entries. -/
theorem xorGluingMatrix_bottom_external {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) (bottom : Fin 2) (column : Fin n) :
    xorGluingMatrix A source target ⟨bottom.val, by omega⟩ (Fin.castAdd 4 column) = 0 := by
  simp only [xorGluingMatrix, Fin.val_castAdd,
    dite_eq_left bottom.isLt, dite_eq_left column.isLt]

/-- The signed bottom entries are the unchanged third and fourth rows of the port gadget. -/
theorem xorGluingMatrix_bottom_internal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) (bottom : Fin 2) (column : Fin 4) :
    xorGluingMatrix A source target ⟨bottom.val, by omega⟩ (Fin.natAdd n column) =
      xorPortMatrix ⟨bottom.val + 2, by omega⟩ column := by
  have hcol : ¬n + column.val < n := by omega
  simp only [xorGluingMatrix, Fin.val_natAdd,
    dite_eq_left bottom.isLt, dite_eq_right hcol, Nat.add_sub_cancel_left]

/-- The external matrix survives in its original row and column order. -/
theorem xorGluingMatrix_external {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) (row column : Fin n) :
    xorGluingMatrix A source target ⟨row.val + 2, by omega⟩ (Fin.castAdd 4 column) =
      A row column := by
  have hbottom : ¬row.val + 2 < 2 := by omega
  have hexternal : row.val + 2 < n + 2 := by omega
  simp only [xorGluingMatrix, Fin.val_castAdd, dite_eq_right hbottom,
    dite_eq_left hexternal, dite_eq_left column.isLt, Nat.add_sub_cancel_right]

/-- An external row connects to its declared port target and to no other gadget column. -/
theorem xorGluingMatrix_external_internal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) (row : Fin n) (column : Fin 4) :
    xorGluingMatrix A source target ⟨row.val + 2, by omega⟩ (Fin.natAdd n column) =
      if hport : column.val < 2 then
        if row = target ⟨column.val, hport⟩ then 1 else 0
      else 0 := by
  have hbottom : ¬row.val + 2 < 2 := by omega
  have hexternal : row.val + 2 < n + 2 := by omega
  have hcol : ¬n + column.val < n := by omega
  simp only [xorGluingMatrix, Fin.val_natAdd, dite_eq_right hbottom, dite_eq_left hexternal,
    dite_eq_right hcol, Nat.add_sub_cancel_right, Nat.add_sub_cancel_left]
  by_cases hport : column.val < 2
  · have hsum : n + column.val < n + 2 := by omega
    simp only [dite_eq_left hsum, dite_eq_left hport]
  · have hsum : ¬n + column.val < n + 2 := by omega
    simp only [dite_eq_right hsum, dite_eq_right hport]

/-- A top port row receives an edge from exactly its declared external source. -/
theorem xorGluingMatrix_top_external {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) (port : Fin 2) (column : Fin n) :
    xorGluingMatrix A source target ⟨n + 2 + port.val, by omega⟩ (Fin.castAdd 4 column) =
      if column = source port then 1 else 0 := by
  have hbottom : ¬n + 2 + port.val < 2 := by omega
  have hexternal : ¬n + 2 + port.val < n + 2 := by omega
  simp only [xorGluingMatrix, Fin.val_castAdd, dite_eq_right hbottom,
    dite_eq_right hexternal, dite_eq_left column.isLt, Nat.add_sub_cancel_left]

/-- The two top port rows keep the first two rows of the signed gadget. -/
theorem xorGluingMatrix_top_internal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) (port : Fin 2) (column : Fin 4) :
    xorGluingMatrix A source target ⟨n + 2 + port.val, by omega⟩ (Fin.natAdd n column) =
      xorPortMatrix (Fin.castAdd 2 port) column := by
  have hbottom : ¬n + 2 + port.val < 2 := by omega
  have hexternal : ¬n + 2 + port.val < n + 2 := by omega
  have hcol : ¬n + column.val < n := by omega
  simp only [xorGluingMatrix, Fin.val_natAdd, dite_eq_right hbottom,
    dite_eq_right hexternal, dite_eq_right hcol, Nat.add_sub_cancel_left]
  rfl

/-- The attached gadget reduces to its two surviving matched-port minors. -/
theorem xorGluingMatrix_bottom_reduction {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) :
    Matrix.permanent (xorGluingMatrix A source target) = 2 *
      (Matrix.permanent (twoRowMinor (xorGluingMatrix A source target) 0 2) +
        Matrix.permanent (twoRowMinor (xorGluingMatrix A source target) 1 1)) := by
  apply permanent_xor_bottomRows
  · intro column
    exact xorGluingMatrix_bottom_external A source target 0 column
  · intro column
    exact xorGluingMatrix_bottom_external A source target 1 column
  · intro column
    exact xorGluingMatrix_bottom_internal A source target 0 column
  · intro column
    exact xorGluingMatrix_bottom_internal A source target 1 column

end Permanents
