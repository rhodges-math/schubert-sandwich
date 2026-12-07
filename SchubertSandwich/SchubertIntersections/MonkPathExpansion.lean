import SchubertSandwich.SchubertIntersections.ChainRecursion
import SchubertSandwich.SchubertIntersections.CoefficientSymmetry
import SchubertSandwich.SchubertIntersections.IdentityCoefficient
import SchubertSandwich.SchubertIntersections.MonkCutConvolution

/-! # Expanding ordered products of Schubert divisors

Cut convolution is associativity when the last factor is a divisor. Iterating it
identifies the coefficient of a divisor word times a basis class with its
crossing-chain count, using the expansion of the divisor word at the identity.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation
open scoped BigOperators Classical

/-- The number of saturated chains crossing the cuts in the given order. -/
def monkChainCount {n m : ℕ} (cuts : Fin m → Fin (n - 1))
    (u w : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card {edges : Fin m → Fin n × Fin n // MonkChain cuts u w edges}

/-- A chain with no steps has the same start and end. -/
theorem monkChainCount_zero {n : ℕ} (cuts : Fin 0 → Fin (n - 1))
    (u w : Equiv.Perm (Fin n)) : monkChainCount cuts u w = if u = w then 1 else 0 := by
  by_cases h : u = w
  · rw [ite_eq_left h]
    let edges : Fin 0 → Fin n × Fin n := fun i => Fin.elim0 i
    let : Unique {edges : Fin 0 → Fin n × Fin n // MonkChain cuts u w edges} :=
      { default := ⟨edges, (monkChain_zero_iff cuts u w edges).mpr h⟩
        uniq := fun a => Subtype.ext (funext fun i => Fin.elim0 i) }
    exact Nat.card_unique
  · rw [ite_eq_right h]
    apply Finite.card_eq_zero_iff.mpr
    exact ⟨fun a => h ((monkChain_zero_iff cuts u w a.val).mp a.property)⟩

/-- Crossing chains with a final cut are counted by their admissible predecessors. -/
theorem monkChainCount_snoc {n m : ℕ} (cuts : Fin m → Fin (n - 1))
    (cut : Fin (n - 1)) (u w : Equiv.Perm (Fin n)) :
    monkChainCount (Fin.snoc cuts cut) u w =
      ∑ z : Equiv.Perm (Fin n), if MonkCover cut z w then monkChainCount cuts u z else 0 :=
  card_monkChain_snoc cut cuts u w

/-- Multiplying the identity expansion of an ordered divisor word by the class
indexed by `v` gives the number of crossing chains from `v` to `w`. -/
theorem monkChainCount_expansion {n m : ℕ} (cuts : Fin m → Fin (n - 1))
    (v w : Equiv.Perm (Fin n)) :
    (∑ x : Equiv.Perm (Fin n), monkChainCount cuts 1 x * schubertCoefficient x v w) =
      monkChainCount cuts v w := by
  induction m generalizing w with
  | zero =>
      simp only [monkChainCount_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true, schubertCoefficient_comm 1 v w, schubertCoefficient_identity]
  | succ m ih =>
      let earlier := Fin.init cuts
      let cut := cuts (Fin.last m)
      have hcuts : Fin.snoc earlier cut = cuts :=
        Fin.snoc_init_self (α := fun _ : Fin (m + 1) => Fin (n - 1)) cuts
      let P := Equiv.Perm (Fin n)
      let a := monkChainCount earlier 1
      rw [← hcuts, monkChainCount_snoc earlier cut v w]
      calc
        _ = ∑ x : P, ∑ z : P,
            a z * (if MonkCover cut z x then schubertCoefficient x v w else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [monkChainCount_snoc, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro z _
          by_cases h : MonkCover cut z x <;> simp [h, a]
        _ = ∑ z : P, a z *
            ∑ x : P, if MonkCover cut z x then schubertCoefficient v x w else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro z _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [schubertCoefficient_comm x v w]
        _ = ∑ z : P, ∑ y : P,
            if MonkCover cut y w then a z * schubertCoefficient z v y else 0 := by
          apply Finset.sum_congr rfl
          intro z _
          rw [schubertCoefficient_cutConvolution cut v z w, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro y _
          by_cases h : MonkCover cut y w <;> simp [h, schubertCoefficient_comm v z y]
        _ = ∑ y : P, if MonkCover cut y w then monkChainCount earlier v y else 0 := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro y _
          by_cases h : MonkCover cut y w
          · simp only [h, ite_true, a]
            exact ih earlier y
          · simp [h]

end SchubertIntersections
