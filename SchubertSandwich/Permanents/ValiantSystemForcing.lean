import SchubertSandwich.Permanents.ValiantSystems
import Mathlib.LinearAlgebra.Matrix.RowCol

/-!
# External row constraints in an XOR system

A row outside all marked targets keeps zero entries in every gadget column. Updating such a row
in the base matrix therefore updates precisely its shifted external row in the complete system.
-/

namespace Permanents

/-- Updating a disjoint base row changes only its shifted external row in the uniform entry
formula. -/
theorem xorSystemEntry_updateRow (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (forced : ℕ) (incoming : ℕ → ℤ)
    (hforced : forced < vertices)
    (hdisjoint : ∀ k < gadgets, ∀ port < 2, forced ≠ target k port) (row column : ℕ) :
    xorSystemEntry vertices gadgets (Function.update A forced incoming) source target row column =
      if row = 2 * gadgets + forced then
        if column < vertices then incoming column else 0
      else xorSystemEntry vertices gadgets A source target row column := by
  by_cases hrow : row = 2 * gadgets + forced
  · subst row
    have hbottom : ¬2 * gadgets + forced < 2 * gadgets := by omega
    have hexternal : 2 * gadgets + forced < 2 * gadgets + vertices := by omega
    by_cases hcol : column < vertices
    · simp [xorSystemEntry, hbottom, hexternal, hcol, Function.update]
    · by_cases hport : (column - vertices) / 4 < gadgets ∧ (column - vertices) % 4 < 2
      · have hne := hdisjoint _ hport.1 _ hport.2
        simp [xorSystemEntry, hbottom, hexternal, hcol, hport, hne]
      · simp [xorSystemEntry, hbottom, hexternal, hcol]
        intro hblock hsmall
        exact (hport ⟨hblock, by omega⟩).elim
  · by_cases hbottom : row < 2 * gadgets
    · simp [xorSystemEntry, hbottom, hrow]
    · by_cases hexternal : row < 2 * gadgets + vertices
      · by_cases hcol : column < vertices
        · have hinner : row - 2 * gadgets ≠ forced := by omega
          simp [xorSystemEntry, hbottom, hexternal, hcol, hrow, Function.update, hinner]
        · simp [xorSystemEntry, hbottom, hexternal, hcol, hrow]
      · simp [xorSystemEntry, hbottom, hexternal, hrow]

/-- A disjoint base-row update is the corresponding finite row update of the complete matrix. -/
theorem xorSystemMatrix_updateRow (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (forced : ℕ) (incoming : ℕ → ℤ)
    (hforced : forced < vertices)
    (hdisjoint : ∀ k < gadgets, ∀ port < 2, forced ≠ target k port) :
    xorSystemMatrix vertices gadgets (Function.update A forced incoming) source target =
      (xorSystemMatrix vertices gadgets A source target).updateRow
        ⟨2 * gadgets + forced, by omega⟩
        (fun column => if column.val < vertices then incoming column.val else 0) := by
  funext row column
  let pivot : Fin (vertices + 4 * gadgets) := ⟨2 * gadgets + forced, by omega⟩
  have hentry := xorSystemEntry_updateRow vertices gadgets A source target forced incoming
    hforced hdisjoint row.val column.val
  by_cases hrow : row = pivot
  · have hval : row.val = 2 * gadgets + forced := congrArg Fin.val hrow
    rw [ite_eq_left hval] at hentry
    have hself :
        ((xorSystemMatrix vertices gadgets A source target).updateRow pivot
          (fun j => if j.val < vertices then incoming j.val else 0)) row column =
            (if column.val < vertices then incoming column.val else 0) :=
      (congrArg (fun r =>
        ((xorSystemMatrix vertices gadgets A source target).updateRow pivot
          (fun j => if j.val < vertices then incoming j.val else 0)) r column) hrow).trans
            (congrFun Matrix.updateRow_self column)
    exact hentry.trans hself.symm
  · have hval : row.val ≠ 2 * gadgets + forced := fun h => hrow (Fin.ext h)
    rw [ite_eq_right hval] at hentry
    exact hentry.trans (congrFun (Matrix.updateRow_ne
      (M := xorSystemMatrix vertices gadgets A source target)
      (b := fun j => if j.val < vertices then incoming j.val else 0) hrow) column).symm

/-- Forcing one disjoint base edge gives the same single-edge row in the uniform matrix. -/
theorem xorSystemMatrix_forceEdge (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ) (forcedSource forcedTarget : ℕ)
    (hsource : forcedSource < vertices) (htarget : forcedTarget < vertices)
    (hdisjoint : ∀ k < gadgets, ∀ port < 2, forcedTarget ≠ target k port) :
    xorSystemMatrix vertices gadgets
      (Function.update A forcedTarget (fun column => if column = forcedSource then 1 else 0))
      source target =
      (xorSystemMatrix vertices gadgets A source target).updateRow
        ⟨2 * gadgets + forcedTarget, by omega⟩
        (fun column => if column = ⟨forcedSource, by omega⟩ then 1 else 0) := by
  have hrow : (fun column : Fin (vertices + 4 * gadgets) => if column.val < vertices then
      (if column.val = forcedSource then (1 : ℤ) else 0) else 0) =
      (fun column => if column = (⟨forcedSource, by omega⟩ : Fin (vertices + 4 * gadgets))
        then 1 else 0) := by
    funext column
    by_cases hcol : column.val < vertices
    · simp only [ite_eq_left hcol, Fin.ext_iff]
    · have hne : column.val ≠ forcedSource := by omega
      simp only [ite_eq_right hcol, Fin.ext_iff, ite_eq_right hne]
  rw [xorSystemMatrix_updateRow vertices gadgets A source target forcedTarget _ htarget hdisjoint,
    hrow]

end Permanents
