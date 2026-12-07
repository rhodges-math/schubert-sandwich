import SchubertSandwich.FlagVarieties.TypeA.Permutations.MonkCovers
import Mathlib.Tactic.Group

/-! # Covers obtained by swapping consecutive values

After inversion, a transposition of consecutive values becomes an adjacent-position
ascent. Invariance of inversion length under inversion supplies its cover length.
-/

namespace SchubertIntersections

open Schubert Schubert.FinPermutation

/-- Swapping increasing positions with consecutive increasing values raises length by one. -/
theorem length_mul_swap_of_adjacent_values {n : ℕ} (x : Equiv.Perm (Fin n)) (p q : Fin n)
    (hpq : p < q) (hvalues : (x q).val = (x p).val + 1) :
    length (x * Equiv.swap p q) = length x + 1 := by
  let a : AdjacentPosition n := ⟨x p, by have := (x q).isLt; omega⟩
  have har : a.right = x q := by
    apply Fin.ext
    exact hvalues.symm
  have hascent : x.symm a.left < x.symm a.right := by
    simpa only [har, a, Equiv.symm_apply_apply] using hpq
  have hconj : x * Equiv.swap p q * x⁻¹ = Equiv.swap (x p) (x q) := by
    change (x.symm.trans (Equiv.swap p q)).trans x = _
    exact Equiv.symm_trans_swap_trans p q x
  have hright : Equiv.swap p q * x⁻¹ = x⁻¹ * Equiv.swap (x p) (x q) := by
    calc
      _ = x⁻¹ * (x * Equiv.swap p q * x⁻¹) := by group
      _ = _ := congrArg (fun z => x⁻¹ * z) hconj
  have hswap : (Equiv.swap p q : Equiv.Perm (Fin n))⁻¹ = Equiv.swap p q := by
    ext i
    simp
  have hinv : (x * Equiv.swap p q).symm = rightAdjacentSwap x.symm a := by
    change (x * Equiv.swap p q)⁻¹ = x⁻¹ * Equiv.swap a.left a.right
    rw [mul_inv_rev, hswap, har]
    exact hright
  have hlen := length_rightAdjacentSwap_of_ascent x.symm a hascent
  rw [← hinv] at hlen
  simpa only [length_symm] using hlen.symm

end SchubertIntersections
