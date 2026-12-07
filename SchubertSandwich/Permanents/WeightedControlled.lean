import SchubertSandwich.Permanents.WeightedContraction
import Mathlib.Data.Matrix.Block
import Mathlib.Data.List.FinRange

/-! # Selected edge subdivisions

Each private vertex either stays on a unit loop or forces one original source-to-target
edge. Distinct sources allow these forced edges to be applied by successive column updates.
-/

namespace Permanents

/-- One private vertex per controlled edge, with a loop precisely when that edge is unselected. -/
def controlledMatrix {ι R : Type*} [DecidableEq ι] [Zero R] [One R] {m : ℕ}
    (A : Matrix ι ι R) (source target : Fin m → ι) (selected : Fin m → Bool) :
    Matrix (ι ⊕ Fin m) (ι ⊕ Fin m) R :=
  Matrix.fromBlocks A (fun i k => if i = target k then 1 else 0)
    (fun k j => if selected k then (if j = source k then 1 else 0) else 0)
    (Matrix.diagonal fun k => if selected k then 0 else 1)

/-- Apply the selected forced columns in the specified finite right-fold order. -/
def controlledColumns {ι R : Type*} [DecidableEq ι] [Zero R] [One R] {m : ℕ}
    (A : Matrix ι ι R) (source target : Fin m → ι) (selected : Fin m → Bool) : Matrix ι ι R :=
  (List.finRange m).foldr (fun k B => if selected k then
    B.updateCol (source k) (fun i => if i = target k then 1 else 0) else B) A

/-- Forcing a private row selects precisely that edge, without assumptions on the source labels. -/
theorem controlledMatrix_forceRow {ι R : Type*} [DecidableEq ι] [Zero R] [One R] {m : ℕ}
    (A : Matrix ι ι R) (source target : Fin m → ι) (selected : Fin m → Bool) (k : Fin m) :
    (controlledMatrix A source target selected).updateRow (.inr k)
      (fun j => if j = .inl (source k) then 1 else 0) =
      controlledMatrix A source target (Function.update selected k true) := by
  funext row col
  cases row with
  | inl row => cases col <;> simp [controlledMatrix, Matrix.fromBlocks, Matrix.updateRow_apply]
  | inr row =>
    by_cases hr : row = k
    · subst row
      cases col <;> simp [controlledMatrix, Matrix.fromBlocks, Matrix.updateRow_apply,
        Matrix.diagonal_apply]
    · cases col <;> simp [controlledMatrix, Matrix.fromBlocks, Matrix.updateRow_apply,
        Matrix.diagonal_apply, hr]

private theorem controlledFold_source {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    {m : ℕ} (A : Matrix ι ι R) (source target : Fin m → ι) (selected : Fin m → Bool)
    (hsource : Function.Injective source) (i : ι) (k : Fin m) (indices : List (Fin m)) :
    (indices.foldr (fun j B => if selected j then
      B.updateCol (source j) (fun row => if row = target j then 1 else 0) else B) A) i (source k) =
      if k ∈ indices ∧ selected k = true then (if i = target k then 1 else 0)
      else A i (source k) := by
  induction indices with
  | nil => simp
  | cons j indices ih =>
    by_cases hj : j = k
    · subst j
      cases hk : selected k <;> simp [hk, ih]
    · have hne : source k ≠ source j := hsource.ne (Ne.symm hj)
      cases hflag : selected j <;> simp [hflag, hne, ih, Ne.symm hj]

/-- A controlled source column is forced precisely when its own selection bit is true. -/
theorem controlledColumns_source {ι R : Type*} [DecidableEq ι] [Zero R] [One R] {m : ℕ}
    (A : Matrix ι ι R) (source target : Fin m → ι) (selected : Fin m → Bool)
    (hsource : Function.Injective source) (i : ι) (k : Fin m) :
    controlledColumns A source target selected i (source k) =
      if selected k then (if i = target k then 1 else 0) else A i (source k) := by
  simpa only [controlledColumns, List.mem_finRange, true_and] using
    controlledFold_source A source target selected hsource i k (List.finRange m)

private theorem controlledFold_other {ι R : Type*} [DecidableEq ι] [Zero R] [One R]
    {m : ℕ} (A : Matrix ι ι R) (source target : Fin m → ι) (selected : Fin m → Bool)
    (i j : ι) (hfresh : ∀ k, j ≠ source k) (indices : List (Fin m)) :
    (indices.foldr (fun k B => if selected k then
      B.updateCol (source k) (fun row => if row = target k then 1 else 0) else B) A) i j =
      A i j := by
  induction indices with
  | nil => rfl
  | cons k indices ih =>
    cases hflag : selected k <;> simp [hflag, hfresh k, ih]

/-- A column outside the controlled sources keeps every original entry. -/
theorem controlledColumns_other {ι R : Type*} [DecidableEq ι] [Zero R] [One R] {m : ℕ}
    (A : Matrix ι ι R) (source target : Fin m → ι) (selected : Fin m → Bool)
    (i j : ι) (hfresh : ∀ k, j ≠ source k) :
    controlledColumns A source target selected i j = A i j :=
  controlledFold_other A source target selected i j hfresh (List.finRange m)

private theorem controlledFold_submatrix {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]
    [Zero R] [One R] {m : ℕ} (A : Matrix κ κ R) (e : ι ≃ κ)
    (source target : Fin m → ι) (selected : Fin m → Bool) (indices : List (Fin m)) :
    indices.foldr (fun k B => if selected k then
      B.updateCol (source k) (fun i => if i = target k then 1 else 0) else B)
      (A.submatrix e e) =
      (indices.foldr (fun k B => if selected k then
        B.updateCol (e (source k)) (fun i => if i = e (target k) then 1 else 0) else B)
        A).submatrix e e := by
  induction indices with
  | nil => rfl
  | cons k indices ih =>
    cases h : selected k <;> simp only [List.foldr_cons, h, Bool.false_eq_true,
      ite_false, ite_true]
    · exact ih
    · rw [ih]
      funext i j
      simp [Matrix.submatrix, Matrix.updateCol_apply, e.injective.eq_iff]

/-- Reindexing an original matrix reindexes each selected forced column by the same equivalence. -/
theorem controlledColumns_submatrix {ι κ R : Type*} [DecidableEq ι] [DecidableEq κ]
    [Zero R] [One R] {m : ℕ} (A : Matrix κ κ R) (e : ι ≃ κ)
    (source target : Fin m → ι) (selected : Fin m → Bool) :
    controlledColumns (A.submatrix e e) source target selected =
      (controlledColumns A (e ∘ source) (e ∘ target) selected).submatrix e e :=
  controlledFold_submatrix A e source target selected (List.finRange m)

end Permanents
