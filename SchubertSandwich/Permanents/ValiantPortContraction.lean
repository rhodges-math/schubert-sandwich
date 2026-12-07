import SchubertSandwich.Permanents.SignedPermanentReindex
import SchubertSandwich.Permanents.WeightedContraction
import Mathlib.Data.Matrix.Block
import Mathlib.Tactic.FinCases

/-!
# Contracting the remaining forced port column

A port block with one forced column reduces to a zero-loop private vertex. Its incoming row and
outgoing target force precisely one external matching edge.
-/

noncomputable section

namespace Permanents

open Finset

/-- A forced port column leaves the other port's single external matching edge. -/
theorem permanent_forced_portBlock {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A : Matrix ι ι R) (source : Fin 2 → ι) (target : ι) (forced : Fin 2) :
    Matrix.permanent (Matrix.fromBlocks A
      (fun (row : ι) (port : Fin 2) =>
        if port = 0 then if row = target then 1 else 0 else 0)
      (fun port column => if column = source port then 1 else 0)
      (fun (row column : Fin 2) => if row = forced ∧ column = 1 then 1 else 0)) =
        Matrix.permanent (A.updateRow target
          (fun column => if column = source forced.rev then 1 else 0)) := by
  let rows : Option (Option ι) ≃ ι ⊕ Fin 2 :=
    { toFun := fun value => match value with
        | none => Sum.inr forced
        | some none => Sum.inr forced.rev
        | some (some index) => Sum.inl index
      invFun := fun value => match value with
        | Sum.inl index => some (some index)
        | Sum.inr port => if port = forced then none else some none
      left_inv := by
        intro value
        cases value with
        | none => simp
        | some value =>
            cases value with
            | none => fin_cases forced <;> simp [Fin.rev]
            | some index => rfl
      right_inv := by
        intro value
        cases value with
        | inl index => rfl
        | inr port => fin_cases forced <;> fin_cases port <;> rfl }
  let cols : Option (Option ι) ≃ ι ⊕ Fin 2 :=
    { toFun := fun value => match value with
        | none => Sum.inr 1
        | some none => Sum.inr 0
        | some (some index) => Sum.inl index
      invFun := fun value => match value with
        | Sum.inl index => some (some index)
        | Sum.inr port => if port = 1 then none else some none
      left_inv := by intro value; cases value with
        | none => rfl
        | some value => cases value <;> rfl
      right_inv := by intro value; cases value with
        | inl index => rfl
        | inr port => fin_cases port <;> rfl }
  let block : Matrix (ι ⊕ Fin 2) (ι ⊕ Fin 2) R := Matrix.fromBlocks A
    (fun (row : ι) (port : Fin 2) =>
      if port = 0 then if row = target then 1 else 0 else 0)
    (fun port column => if column = source port then 1 else 0)
    (fun (row column : Fin 2) => if row = forced ∧ column = 1 then 1 else 0)
  let B : Matrix (Option (Option ι)) (Option (Option ι)) R := block.submatrix rows cols
  have hzero (row : Option ι) : B (some row) none = 0 := by
    cases row with
    | none => fin_cases forced <;> simp [B, block, rows, cols, Fin.rev, Matrix.fromBlocks]
    | some index => simp [B, block, rows, cols, Matrix.fromBlocks]
  have hsum : ∑ row : Option ι, B (some row) none * Matrix.permanent
      (fun i j : Option ι => B (Equiv.swap none (some row) (some i)) (some j)) = 0 := by
    apply Finset.sum_eq_zero
    intro row _
    exact (congrArg (fun value => value * Matrix.permanent
      (fun i j : Option ι => B (Equiv.swap none (some row) (some i)) (some j))) (hzero row)).trans
        (zero_mul _)
  have hunit : B none none = 1 := by simp [B, block, rows, cols, Matrix.fromBlocks]
  have hremaining : (fun i j : Option ι => B (some i) (some j)) =
      oneOutMatrix A target (fun column => if column = source forced.rev then 1 else 0) 1 0 := by
    funext row column
    cases row <;> cases column <;> simp [B, block, rows, cols, oneOutMatrix, Matrix.fromBlocks]
  have hexpand := permanent_expand_option B
  rw [Fintype.sum_option, hsum, add_zero, hunit, one_mul] at hexpand
  have htop : Matrix.permanent B = Matrix.permanent
      (oneOutMatrix A target (fun column => if column = source forced.rev then 1 else 0) 1 0) := by
    simpa only [Equiv.swap_self, Equiv.refl_apply, hremaining] using hexpand
  calc
    Matrix.permanent block = Matrix.permanent B := (permanent_reindex block rows cols).symm
    _ = _ := htop.trans (by
      simpa only [zero_mul, one_mul, zero_add] using
        permanent_oneOutMatrix A target (fun column => if column = source forced.rev then 1 else 0)
          (1 : R) 0)

end Permanents
