import SchubertSandwich.Permanents.ValiantGraphBlocks
import SchubertSandwich.Permanents.ValiantCycleWeightsPermanent
import SchubertSandwich.Permanents.SignedPermanentBlocks
import SchubertSandwich.Permanents.SignedPermanentReindex

/-! # The permanent of the selected original blocks

Disjoint variable and clause components multiply their permanents. Each component
contributes its variable-consistency or clause-satisfaction factor, including empty fibres.
-/

namespace Permanents

open Finset

private theorem permanent_two_blocks {ι κ : Type} {R : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommSemiring R] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    Matrix.permanent (Matrix.fromBlocks A 0 0 B) = Matrix.permanent A * Matrix.permanent B := by
  let : ∀ b : Bool, Fintype (bif b then κ else ι)
    | false => inferInstanceAs (Fintype ι)
    | true => inferInstanceAs (Fintype κ)
  let : ∀ b : Bool, DecidableEq (bif b then κ else ι)
    | false => inferInstanceAs (DecidableEq ι)
    | true => inferInstanceAs (DecidableEq κ)
  let family : ∀ b : Bool, Matrix (bif b then κ else ι) (bif b then κ else ι) R
    | false => A
    | true => B
  let e := Equiv.sumEquivSigmaBool ι κ
  have hm : (Matrix.blockDiagonal' family).submatrix e e = Matrix.fromBlocks A 0 0 B := by
    funext row col
    cases row <;> cases col <;> rfl
  calc
    _ = Matrix.permanent ((Matrix.blockDiagonal' family).submatrix e e) :=
      congrArg Matrix.permanent hm.symm
    _ = Matrix.permanent (Matrix.blockDiagonal' family) := permanent_reindex _ e e
    _ = ∏ b, Matrix.permanent (family b) := permanent_blockDiagonal' family
    _ = _ := by simp [family, mul_comm]

namespace ClauseSystem

variable {V C M : ℕ}

/-- The selected original graph has exactly the product of its variable and clause factors. -/
theorem selectedBlocks_permanent (system : ClauseSystem V C M) (choice : Fin M → Fin 2) :
    Matrix.permanent (system.selectedBlocks choice) =
      (∏ v : Fin V, system.variableFactor choice v) *
      ∏ c : Fin C, system.clauseFactor choice c := by
  change Matrix.permanent (Matrix.fromBlocks
    (Matrix.blockDiagonal' (system.variableSelectedMatrix choice)) 0 0
    (Matrix.blockDiagonal' (system.clauseSelectedMatrix choice))) = _
  calc
    _ = Matrix.permanent (Matrix.blockDiagonal' (system.variableSelectedMatrix choice)) *
        Matrix.permanent (Matrix.blockDiagonal' (system.clauseSelectedMatrix choice)) :=
      permanent_two_blocks _ _
    _ = (∏ v, Matrix.permanent (system.variableSelectedMatrix choice v)) *
        ∏ c, Matrix.permanent (system.clauseSelectedMatrix choice c) :=
      congrArg₂ (fun x y : ℤ => x * y)
        (permanent_blockDiagonal' (system.variableSelectedMatrix choice))
        (permanent_blockDiagonal' (system.clauseSelectedMatrix choice))
    _ = _ := by
      apply congrArg₂ (fun x y : ℤ => x * y)
      · apply prod_congr rfl
        intro v _
        exact system.variableSelectedMatrix_permanent choice v
      · apply prod_congr rfl
        intro c _
        exact system.clauseSelectedMatrix_permanent choice c

end ClauseSystem

end Permanents
