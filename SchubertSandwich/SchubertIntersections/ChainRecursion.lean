import SchubertSandwich.SchubertIntersections.ChainDecomposition
import SchubertSandwich.SchubertIntersections.SeparatedProducts
import Mathlib.SetTheory.Cardinal.NatCard

/-! # The cut convolution determines the coefficient of a separated product -/

namespace SchubertIntersections

open Schubert.FinPermutation (MonkCover)
open scoped BigOperators Classical

private theorem card_monkChain_zero {n : ℕ} (cuts : Fin 0 → Fin (n - 1))
    (u w : Equiv.Perm (Fin n)) :
    Nat.card {edges : Fin 0 → Fin n × Fin n // MonkChain cuts u w edges} =
      if u = w then 1 else 0 := by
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

end SchubertIntersections
