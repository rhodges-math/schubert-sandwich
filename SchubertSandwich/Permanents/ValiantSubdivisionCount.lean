import SchubertSandwich.Permanents.ValiantSubdivisions
import SchubertSandwich.Permanents.ValiantSystemTally

/-!
# Counting XOR attachments on subdivided edges

Private target vertices distinguish every marked port. The XOR tally and private-vertex
contraction therefore reduce the whole graph to the original selected-column matrices.
-/

namespace Permanents

open Finset

/-- Subdivided XOR pairs count selected column systems, with one factor of two per pair. -/
theorem permanent_subdivision_xorSystem (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ)
    (hsource : ∀ k < gadgets, ∀ p < 2, source k p < vertices)
    (htarget : ∀ k < gadgets, ∀ p < 2, target k p < vertices)
    (hinjective : Function.Injective (fun pair : Fin gadgets × Fin 2 =>
      source pair.1.val pair.2.val)) :
    Matrix.permanent (xorSystemMatrix (vertices + 2 * gadgets) gadgets
      (subdivisionEntry vertices gadgets A target) source
      (fun k p => vertices + 2 * k + p)) =
      (2 : ℤ) ^ gadgets * ∑ choice : Fin gadgets → Fin 2,
        Matrix.permanent (controlledColumns
          (fun row column : Fin vertices => A row.val column.val)
          (fun edge : Fin (2 * gadgets) =>
            ⟨source (edge.val / 2) (edge.val % 2),
              hsource _ (by have := edge.isLt; omega) _ (Nat.mod_lt _ (by omega))⟩)
          (fun edge : Fin (2 * gadgets) =>
            ⟨target (edge.val / 2) (edge.val % 2),
              htarget _ (by have := edge.isLt; omega) _ (Nat.mod_lt _ (by omega))⟩)
          (subdivisionChoice gadgets choice)) := by
  have hsource' : ∀ k < gadgets, ∀ p < 2, source k p < vertices + 2 * gadgets := by
    intro k hk p hp
    have := hsource k hk p hp
    omega
  have htarget' : ∀ k < gadgets, ∀ p < 2,
      vertices + 2 * k + p < vertices + 2 * gadgets := by
    intro k hk p hp
    omega
  rw [permanent_xorSystemMatrix _ _ _ _ _ hsource' htarget'
    (subdivisionTarget_injective vertices gadgets)]
  apply congrArg ((2 : ℤ) ^ gadgets * ·)
  apply Finset.sum_congr rfl
  intro choice _
  have hmatrix := selected_subdivisionEntry vertices gadgets A source target choice hsource htarget
  have hinj : Function.Injective (fun edge : Fin (2 * gadgets) =>
      (⟨source (edge.val / 2) (edge.val % 2),
        hsource _ (by have := edge.isLt; omega) _ (Nat.mod_lt _ (by omega))⟩ : Fin vertices)) := by
    intro first second heq
    have hp : ((⟨first.val / 2, by have := first.isLt; omega⟩,
        ⟨first.val % 2, Nat.mod_lt _ (by omega)⟩) : Fin gadgets × Fin 2) =
      (⟨second.val / 2, by have := second.isLt; omega⟩,
        ⟨second.val % 2, Nat.mod_lt _ (by omega)⟩) :=
      hinjective (congrArg Fin.val heq)
    have hdiv := congrArg (fun pair : Fin gadgets × Fin 2 => pair.1.val) hp
    have hmod := congrArg (fun pair : Fin gadgets × Fin 2 => pair.2.val) hp
    apply Fin.ext
    change first.val / 2 = second.val / 2 at hdiv
    change first.val % 2 = second.val % 2 at hmod
    omega
  calc
    _ = Matrix.permanent (fun row column : Fin vertices ⊕ Fin (2 * gadgets) =>
        selectedBaseEntries gadgets (subdivisionEntry vertices gadgets A target)
          source (fun k p => vertices + 2 * k + p) choice
          (finSumFinEquiv row).val (finSumFinEquiv column).val) :=
      (permanent_reindex _ finSumFinEquiv finSumFinEquiv).symm
    _ = _ := (congrArg Matrix.permanent hmatrix).trans
      (permanent_controlledMatrix _ _ _ _ hinj)

end Permanents
