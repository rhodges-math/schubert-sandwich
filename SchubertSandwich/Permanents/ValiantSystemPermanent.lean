import SchubertSandwich.Permanents.ValiantSystemStep
import SchubertSandwich.Permanents.ValiantGluingCorrectness

/-!
# The permanent recurrence for an XOR system

The natural-coordinate step identifies the system with one further attachment, up to the size
equality of its finite index type. The signed XOR identity then separates its two forced edges.
-/

namespace Permanents

/-- Peeling the newest attachment gives twice the sum of its two forced-edge permanents. -/
theorem permanent_xorSystemMatrix_succ (vertices gadgets : ℕ) (A : ℕ → ℕ → ℤ)
    (source target : ℕ → ℕ → ℕ)
    (hsource : ∀ p < 2, source gadgets p < vertices)
    (htarget : ∀ p < 2, target gadgets p < vertices) :
    Matrix.permanent (xorSystemMatrix vertices (gadgets + 1) A source target) = 2 *
      (Matrix.permanent ((xorSystemMatrix vertices gadgets A source target).updateRow
          ⟨2 * gadgets + target gadgets 0, by have h := htarget 0 (by decide); omega⟩
          (fun column => if column =
            ⟨source gadgets 0, by have h := hsource 0 (by decide); omega⟩ then 1 else 0)) +
        Matrix.permanent ((xorSystemMatrix vertices gadgets A source target).updateRow
          ⟨2 * gadgets + target gadgets 1, by have h := htarget 1 (by decide); omega⟩
          (fun column => if column =
            ⟨source gadgets 1, by have h := hsource 1 (by decide); omega⟩ then 1 else 0))) := by
  let sources : Fin 2 → Fin (vertices + 4 * gadgets) := fun p =>
    ⟨source gadgets p.val, by have h := hsource p.val p.isLt; omega⟩
  let targets : Fin 2 → Fin (vertices + 4 * gadgets) := fun p =>
    ⟨2 * gadgets + target gadgets p.val, by have h := htarget p.val p.isLt; omega⟩
  let indexEquiv : Fin (vertices + 4 * (gadgets + 1)) ≃
      Fin ((vertices + 4 * gadgets) + 4) := finCongr (by omega)
  have hmatrix :
      (xorGluingMatrix (xorSystemMatrix vertices gadgets A source target) sources targets).submatrix
          indexEquiv indexEquiv = xorSystemMatrix vertices (gadgets + 1) A source target := by
    funext row column
    exact (xorSystemEntry_succ vertices gadgets A source target hsource htarget
      row.val column.val row.isLt column.isLt).symm
  calc
    _ = Matrix.permanent
        ((xorGluingMatrix (xorSystemMatrix vertices gadgets A source target) sources
          targets).submatrix
          indexEquiv indexEquiv) := congrArg Matrix.permanent hmatrix.symm
    _ = Matrix.permanent
        (xorGluingMatrix (xorSystemMatrix vertices gadgets A source target) sources targets) :=
      permanent_reindex _ indexEquiv indexEquiv
    _ = _ := permanent_xorGluingMatrix _ sources targets

end Permanents
