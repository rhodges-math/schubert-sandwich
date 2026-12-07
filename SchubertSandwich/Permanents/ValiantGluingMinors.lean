import SchubertSandwich.Permanents.ValiantGluing
import Mathlib.Data.Matrix.Block

/-!
# The two surviving port minors

After the signed bottom rows are removed, each surviving minor has one forced internal column.
The external block remains the original matrix, and the remaining port has zero diagonal weight.
-/

namespace Permanents

/-- The `(0, 3)` deletion leaves external columns followed by original port columns one and two. -/
theorem xor_minor03_blocks {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) :
    (twoRowMinor (xorGluingMatrix A source target) 0 2).submatrix
        finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A
        (fun (row : Fin n) (port : Fin 2) =>
          if port = 0 then if row = target 1 then 1 else 0 else 0)
        (fun port column => if column = source port then 1 else 0) !![0, 1; 0, 0] := by
  have hcolumnsExternal (column : Fin n) :
      (Fin.natAdd n (0 : Fin 4)).succAbove
        ((Fin.natAdd n (2 : Fin 3)).succAbove (Fin.castAdd 2 column)) = Fin.castAdd 4 column := by
    rw [succAbove_natAdd_castAdd, succAbove_natAdd_castAdd]
  have hcolumnsInternal (column : Fin 2) :
      (Fin.natAdd n (0 : Fin 4)).succAbove
        ((Fin.natAdd n (2 : Fin 3)).succAbove (Fin.natAdd n column)) =
          Fin.natAdd n (Fin.castAdd 1 column.succ) := by
    rw [succAbove_natAdd, succAbove_natAdd]
    fin_cases column <;> rfl
  have hrowsInternal (row : Fin 2) :
      (Fin.natAdd n row).succ.succ = (⟨n + 2 + row.val, by omega⟩ : Fin (n + 4)) := by
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_natAdd]
    omega
  have hrowsExternal (row : Fin n) :
      (Fin.castAdd 2 row).succ.succ = (⟨row.val + 2, by omega⟩ : Fin (n + 4)) := by
    apply Fin.ext
    rfl
  funext row column
  cases row with
  | inl row =>
      cases column with
      | inl column =>
          change xorGluingMatrix A source target (Fin.castAdd 2 row).succ.succ
            ((Fin.natAdd n (0 : Fin 4)).succAbove
              ((Fin.natAdd n (2 : Fin 3)).succAbove (Fin.castAdd 2 column))) = A row column
          rw [hcolumnsExternal]
          exact xorGluingMatrix_external A source target row column
      | inr column =>
          change xorGluingMatrix A source target (Fin.castAdd 2 row).succ.succ
            ((Fin.natAdd n (0 : Fin 4)).succAbove
              ((Fin.natAdd n (2 : Fin 3)).succAbove (Fin.natAdd n column))) =
                if column = 0 then if row = target 1 then 1 else 0 else 0
          rw [hcolumnsInternal, hrowsExternal]
          fin_cases column
          · simpa using xorGluingMatrix_external_internal A source target row 1
          · simpa using xorGluingMatrix_external_internal A source target row 2
  | inr row =>
      cases column with
      | inl column =>
          change xorGluingMatrix A source target (Fin.natAdd n row).succ.succ
            ((Fin.natAdd n (0 : Fin 4)).succAbove
              ((Fin.natAdd n (2 : Fin 3)).succAbove (Fin.castAdd 2 column))) =
                if column = source row then 1 else 0
          rw [hcolumnsExternal, hrowsInternal]
          exact xorGluingMatrix_top_external A source target row column
      | inr column =>
          change xorGluingMatrix A source target (Fin.natAdd n row).succ.succ
            ((Fin.natAdd n (0 : Fin 4)).succAbove
              ((Fin.natAdd n (2 : Fin 3)).succAbove (Fin.natAdd n column))) =
                (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ) row column
          rw [hcolumnsInternal, hrowsInternal, xorGluingMatrix_top_internal]
          fin_cases row <;> fin_cases column <;> norm_num [xorPortMatrix]

/-- The `(1, 2)` deletion leaves external columns followed by port columns zero and three. -/
theorem xor_minor12_blocks {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (source target : Fin 2 → Fin n) :
    (twoRowMinor (xorGluingMatrix A source target) 1 1).submatrix
        finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks A
        (fun (row : Fin n) (port : Fin 2) =>
          if port = 0 then if row = target 0 then 1 else 0 else 0)
        (fun port column => if column = source port then 1 else 0) !![0, 0; 0, 1] := by
  have hcolumnsExternal (column : Fin n) :
      (Fin.natAdd n (1 : Fin 4)).succAbove
        ((Fin.natAdd n (1 : Fin 3)).succAbove (Fin.castAdd 2 column)) = Fin.castAdd 4 column := by
    rw [succAbove_natAdd_castAdd, succAbove_natAdd_castAdd]
  have hcolumnsInternal (column : Fin 2) :
      (Fin.natAdd n (1 : Fin 4)).succAbove
        ((Fin.natAdd n (1 : Fin 3)).succAbove (Fin.natAdd n column)) =
          Fin.natAdd n (if column = 0 then (0 : Fin 4) else 3) := by
    rw [succAbove_natAdd, succAbove_natAdd]
    fin_cases column <;> rfl
  have hrowsInternal (row : Fin 2) :
      (Fin.natAdd n row).succ.succ = (⟨n + 2 + row.val, by omega⟩ : Fin (n + 4)) := by
    apply Fin.ext
    simp only [Fin.val_succ, Fin.val_natAdd]
    omega
  have hrowsExternal (row : Fin n) :
      (Fin.castAdd 2 row).succ.succ = (⟨row.val + 2, by omega⟩ : Fin (n + 4)) := by
    apply Fin.ext
    rfl
  funext row column
  cases row with
  | inl row =>
      cases column with
      | inl column =>
          change xorGluingMatrix A source target (Fin.castAdd 2 row).succ.succ
            ((Fin.natAdd n (1 : Fin 4)).succAbove
              ((Fin.natAdd n (1 : Fin 3)).succAbove (Fin.castAdd 2 column))) = A row column
          rw [hcolumnsExternal]
          exact xorGluingMatrix_external A source target row column
      | inr column =>
          change xorGluingMatrix A source target (Fin.castAdd 2 row).succ.succ
            ((Fin.natAdd n (1 : Fin 4)).succAbove
              ((Fin.natAdd n (1 : Fin 3)).succAbove (Fin.natAdd n column))) =
                if column = 0 then if row = target 0 then 1 else 0 else 0
          rw [hcolumnsInternal, hrowsExternal]
          fin_cases column
          · simpa using xorGluingMatrix_external_internal A source target row 0
          · simpa using xorGluingMatrix_external_internal A source target row 3
  | inr row =>
      cases column with
      | inl column =>
          change xorGluingMatrix A source target (Fin.natAdd n row).succ.succ
            ((Fin.natAdd n (1 : Fin 4)).succAbove
              ((Fin.natAdd n (1 : Fin 3)).succAbove (Fin.castAdd 2 column))) =
                if column = source row then 1 else 0
          rw [hcolumnsExternal, hrowsInternal]
          exact xorGluingMatrix_top_external A source target row column
      | inr column =>
          change xorGluingMatrix A source target (Fin.natAdd n row).succ.succ
            ((Fin.natAdd n (1 : Fin 4)).succAbove
              ((Fin.natAdd n (1 : Fin 3)).succAbove (Fin.natAdd n column))) =
                (!![0, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) row column
          rw [hcolumnsInternal, hrowsInternal, xorGluingMatrix_top_internal]
          fin_cases row <;> fin_cases column <;> norm_num [xorPortMatrix]

end Permanents
