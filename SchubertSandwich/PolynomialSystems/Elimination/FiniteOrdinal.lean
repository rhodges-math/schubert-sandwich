import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Basic

/-! # Executable mixed-radix addresses for finite products -/

namespace PolynomialSystems

/-- A finite type with specified forward and inverse ordinal addresses. -/
structure FiniteOrdinal (α : Type*) where
  /-- The number of addresses. -/
  size : ℕ
  /-- The bijection between elements and addresses. -/
  index : α ≃ Fin size

namespace FiniteOrdinal

/-- The ordinal of a finite index keeps its original natural address. -/
def fin (n : ℕ) : FiniteOrdinal (Fin n) := ⟨n, Equiv.refl _⟩

/-- False has address zero and true has address one. -/
def bit : FiniteOrdinal Bool where
  size := 2
  index :=
    { toFun := fun x => ⟨x.toNat, by cases x <;> decide⟩
      invFun := fun x => decide (x.val = 1)
      left_inv := by intro x; cases x <;> rfl
      right_inv := Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)) }

variable {α β : Type*}

/-- Product addresses place the right coordinate in the low radix. -/
def prod (A : FiniteOrdinal α) (B : FiniteOrdinal β) : FiniteOrdinal (α × β) :=
  ⟨A.size * B.size, (A.index.prodCongr B.index).trans finProdFinEquiv⟩

/-- Sum addresses put all left values before the right values. -/
def sum (A : FiniteOrdinal α) (B : FiniteOrdinal β) : FiniteOrdinal (α ⊕ β) :=
  ⟨A.size + B.size, (A.index.sumCongr B.index).trans finSumFinEquiv⟩

/-- The omitted value has address zero. -/
def option (A : FiniteOrdinal α) : FiniteOrdinal (Option α) where
  size := A.size + 1
  index :=
    { toFun := fun x => x.elim 0 (fun a => (A.index a).succ)
      invFun := Fin.cases none (fun i => some (A.index.symm i))
      left_inv := by
        rintro (_ | x)
        · rfl
        · exact congrArg some (A.index.symm_apply_apply x)
      right_inv := by
        refine Fin.cases rfl (fun i => ?_)
        exact congrArg Fin.succ (A.index.apply_symm_apply i) }

private def consEquiv (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv := by intro f; funext i; cases i using Fin.cases <;> rfl
  right_inv := by intro p; cases p; rfl

private def tupleIndex (A : FiniteOrdinal α) : ∀ n : ℕ, (Fin n → α) ≃ Fin (A.size ^ n)
  | 0 =>
    { toFun := fun _ => ⟨0, by simp⟩
      invFun := fun _ i => Fin.elim0 i
      left_inv := by intro f; funext i; exact Fin.elim0 i
      right_inv := by
        intro i
        apply Fin.ext
        change 0 = i.val
        have h : i.val < 1 := i.isLt
        omega }
  | n + 1 => (consEquiv n).trans ((A.index.prodCongr (tupleIndex A n)).trans
      (finProdFinEquiv.trans (finCongr (by rw [Nat.pow_succ, Nat.mul_comm]))))

/-- The first entry of a tuple is the highest radix digit. -/
def tuple (A : FiniteOrdinal α) (n : ℕ) : FiniteOrdinal (Fin n → α) := ⟨A.size ^ n, tupleIndex A n⟩

/-- Transfer the same addresses across an explicit equivalence. -/
def comap (e : α ≃ β) (B : FiniteOrdinal β) : FiniteOrdinal α := ⟨B.size, e.trans B.index⟩

end FiniteOrdinal

end PolynomialSystems
