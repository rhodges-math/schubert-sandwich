import SchubertSandwich.Permanents.WeightedControlled
import Mathlib.Data.Fin.SuccPred

/-! # Isolating a final controlled vertex

The last private vertex has one outgoing target. Its loop and incoming row record
whether the corresponding source-to-target edge has been selected.
-/

namespace Permanents

/-- Append one private vertex while leaving original and preceding private vertices in order. -/
def controlledLastEquiv {ι : Type*} (m : ℕ) : Option (ι ⊕ Fin m) ≃ ι ⊕ Fin (m + 1) where
  toFun
    | none => .inr (Fin.last m)
    | some (.inl i) => .inl i
    | some (.inr k) => .inr k.castSucc
  invFun
    | .inl i => some (.inl i)
    | .inr k => Fin.lastCases none (fun k => some (.inr k)) k
  left_inv vertex := by rcases vertex with _ | (i | k) <;> simp
  right_inv vertex := by
    cases vertex with
    | inl i => rfl
    | inr k => exact Fin.lastCases (by simp) (fun k => by simp) k

/-- The controlled matrix decomposes at its last private vertex without a source assumption. -/
theorem controlledMatrix_last {ι R : Type*} [DecidableEq ι] [Zero R] [One R] {m : ℕ}
    (A : Matrix ι ι R) (source target : Fin (m + 1) → ι) (selected : Fin (m + 1) → Bool) :
    (controlledMatrix A source target selected).submatrix
      (controlledLastEquiv m) (controlledLastEquiv m) =
      oneOutMatrix (controlledMatrix A (fun k => source k.castSucc)
        (fun k => target k.castSucc) (fun k => selected k.castSucc)) (.inl (target (Fin.last m)))
        (fun j => if selected (Fin.last m) then
          (if j = .inl (source (Fin.last m)) then 1 else 0) else 0)
        1 (if selected (Fin.last m) then 0 else 1) := by
  have hlast (k : Fin m) : Fin.last m ≠ k.castSucc := (Fin.castSucc_ne_last k).symm
  funext row col
  rcases row with _ | (row | row) <;> rcases col with _ | (col | col) <;>
    simp [controlledLastEquiv, controlledMatrix, Matrix.fromBlocks, Matrix.diagonal_apply,
      oneOutMatrix, hlast]

/-- A column whose source is fresh leaves every private incoming row unchanged. -/
theorem controlledMatrix_forceCol {ι R : Type*} [DecidableEq ι] [Zero R] [One R] {m : ℕ}
    (A : Matrix ι ι R) (source target : Fin m → ι) (selected : Fin m → Bool)
    (s t : ι) (hfresh : ∀ k, source k ≠ s) :
    (controlledMatrix A source target selected).updateCol (.inl s)
      (fun row => if row = .inl t then 1 else 0) =
      controlledMatrix (A.updateCol s (fun row => if row = t then 1 else 0))
        source target selected := by
  funext row col
  cases row with
  | inl row => cases col <;> simp [controlledMatrix, Matrix.fromBlocks, Matrix.updateCol_apply]
  | inr row =>
    cases col with
    | inl col =>
      by_cases hc : col = s
      · subst col
        simp [controlledMatrix, Matrix.fromBlocks, (hfresh row).symm]
      · simp [controlledMatrix, Matrix.fromBlocks, hc]
    | inr col => simp [controlledMatrix, Matrix.fromBlocks]

/-- The finite right fold applies the last selected column before the preceding columns. -/
theorem controlledColumns_last {ι R : Type*} [DecidableEq ι] [Zero R] [One R] {m : ℕ}
    (A : Matrix ι ι R) (source target : Fin (m + 1) → ι) (selected : Fin (m + 1) → Bool) :
    controlledColumns A source target selected =
      controlledColumns (if selected (Fin.last m) then
        A.updateCol (source (Fin.last m)) (fun row => if row = target (Fin.last m) then 1 else 0)
        else A) (fun k => source k.castSucc) (fun k => target k.castSucc)
        (fun k => selected k.castSucc) := by
  unfold controlledColumns
  rw [List.finRange_succ_last, List.foldr_append, List.foldr_cons, List.foldr_nil, List.foldr_map]

end Permanents
