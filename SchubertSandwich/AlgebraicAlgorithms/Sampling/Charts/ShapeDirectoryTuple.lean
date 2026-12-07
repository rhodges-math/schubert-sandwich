import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.OrdinalProductRead

/-! # Individual digits of finite tuple ordinals -/

namespace PolynomialSystems.FiniteOrdinal

variable {α : Type*}

/-- The highest tuple digit is followed by the ordinal of the remaining tuple. -/
theorem tuple_index_succ (A : FiniteOrdinal α) {n : ℕ} (f : Fin (n + 1) → α) :
    ((A.tuple (n + 1)).index f).val =
      (A.index (f 0)).val * A.size ^ n + ((A.tuple n).index (fun i => f i.succ)).val := by
  change ((A.tuple n).index (fun i => f i.succ)).val + A.size ^ n * (A.index (f 0)).val = _
  rw [Nat.mul_comm, Nat.add_comm]

/-- One coordinate of the tuple is read using a quotient and remainder. -/
theorem tuple_index_digit (A : FiniteOrdinal α) {n : ℕ} (f : Fin n → α) (i : Fin n) :
    ((A.tuple n).index f).val / A.size ^ (n - (i.val + 1)) % A.size = (A.index (f i)).val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    let a := (A.index (f 0)).val
    let g : Fin n → α := fun i => f i.succ
    let t := ((A.tuple n).index g).val
    have ha : a < A.size := (A.index (f 0)).isLt
    have ht : t < A.size ^ n := ((A.tuple n).index g).isLt
    have hbase : 0 < A.size := by omega
    rw [tuple_index_succ]
    cases i using Fin.cases with
    | zero =>
      change (a * A.size ^ n + t) / A.size ^ (n + 1 - (0 + 1)) % A.size = a
      rw [show n + 1 - (0 + 1) = n by omega, Nat.mul_comm a, Nat.mul_add_div (Nat.pow_pos hbase),
        Nat.div_eq_of_lt ht, Nat.add_zero, Nat.mod_eq_of_lt ha]
    | succ i =>
      let k := n - (i.val + 1)
      have hpower : n = k + ((n - k - 1) + 1) := by
        have hi := i.isLt
        dsimp [k]
        omega
      have hexp : A.size ^ n = A.size ^ k * (A.size ^ (n - k - 1) * A.size) :=
        calc
          A.size ^ n = A.size ^ (k + ((n - k - 1) + 1)) := congrArg (A.size ^ ·) hpower
          _ = _ := by rw [Nat.pow_add, Nat.pow_succ]
      have hshift : a * A.size ^ n = A.size ^ k * (A.size * (a * A.size ^ (n - k - 1))) := by
        rw [hexp]
        ac_rfl
      change (a * A.size ^ n + t) / A.size ^ (n + 1 - (i.val + 1 + 1)) % A.size =
        (A.index (g i)).val
      rw [show n + 1 - (i.val + 1 + 1) = k by dsimp [k]; omega, hshift,
        Nat.mul_add_div (Nat.pow_pos hbase), Nat.add_comm, Nat.add_mul_mod_self_left]
      exact ih g i

end PolynomialSystems.FiniteOrdinal
