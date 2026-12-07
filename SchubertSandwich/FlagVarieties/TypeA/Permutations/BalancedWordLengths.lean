import SchubertSandwich.FlagVarieties.TypeA.Permutations.CanonicalWords
import Mathlib.Data.Finset.Prod

/-!
# Lengths of the three canonical incidence words

Complementing permutation values complements the inversion count.
The three balanced incidence permutations consequently have total inversion
length `n * (n - 1)`, exactly the number of radial disk coordinates.

## Main results

* `two_mul_length_revPerm` counts all pairs of distinct positions.
* `length_trans_revPerm_add` gives the complementary inversion count.
* `canonicalReducedWord_balanced_length` gives the required total word size.
-/

namespace Schubert.FinPermutation

variable {n : ℕ}

/-- Twice the longest permutation's inversion length is the number of ordered
distinct pairs. -/
theorem two_mul_length_revPerm (n : ℕ) :
    2 * length (Fin.revPerm : FinPermutation n) = n * (n - 1) := by
  have hswap (i j : Fin n) : (i, j) ∈ (increasingPairs n).image Prod.swap ↔ j < i := by
    simp [increasingPairs, Prod.exists, Prod.swap, eq_comm]
  have hsplit : (Finset.univ : Finset (Fin n)).offDiag =
      increasingPairs n ∪ (increasingPairs n).image Prod.swap := by
    ext ⟨i, j⟩
    rw [Finset.mem_offDiag, Finset.mem_union, hswap i j]
    simp only [Finset.mem_univ, true_and, increasingPairs, Finset.mem_filter]
    exact (ne_iff_lt_or_gt : i ≠ j ↔ i < j ∨ j < i)
  have hdisj : Disjoint (increasingPairs n) ((increasingPairs n).image Prod.swap) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    have hp' : p.1 < p.2 := by simpa only [increasingPairs, Finset.mem_filter,
      Finset.mem_univ, true_and] using hp
    exact hp'.asymm ((hswap p.1 p.2).mp hq)
  have hc := congrArg Finset.card hsplit
  rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Prod.swap_injective] at hc
  rw [length, inversionSet_revPerm]
  simpa only [two_mul, Nat.mul_sub_one] using hc.symm

/-- The longest permutation has the flag dimension `n(n-1)/2`. -/
theorem length_revPerm_eq_half (n : ℕ) :
    length (Fin.revPerm : FinPermutation n) = n * (n - 1) / 2 := by
  have := two_mul_length_revPerm n
  omega

/-- Complementing the values of a permutation gives the complementary inversion length. -/
theorem length_trans_revPerm_add (w : FinPermutation n) :
    length (w.trans (Fin.revPerm : FinPermutation n)) + w.length =
      length (Fin.revPerm : FinPermutation n) := by
  have h := length_longestRelative_add w
  have heq : length ((Fin.revPerm : FinPermutation n).trans (w.symm : FinPermutation n)) =
      length (w.trans (Fin.revPerm : FinPermutation n)) := by
    rw [← length_symm ((Fin.revPerm : FinPermutation n).trans (w.symm : FinPermutation n))]
    congr 1
  rwa [heq] at h

/-- The three ordinary Schubert cell indices have total dimension twice the flag dimension. -/
theorem balanced_schubertCell_lengths (u v w : FinPermutation n)
    (hbalanced : w.length = u.length + v.length) :
    length (u.trans (Fin.revPerm : FinPermutation n)) +
      length (v.trans (Fin.revPerm : FinPermutation n)) + length w =
        2 * length (Fin.revPerm : FinPermutation n) := by
  have hu := length_trans_revPerm_add u
  have hv := length_trans_revPerm_add v
  omega
/-- The three prescribed canonical words have exactly `n * (n - 1)` disk factors
in a balanced case. -/
theorem canonicalReducedWord_balanced_length (u v w : FinPermutation n)
    (hbalanced : w.length = u.length + v.length) :
    (canonicalReducedWord (u.trans (Fin.revPerm : FinPermutation n))).length +
      (canonicalReducedWord (v.trans (Fin.revPerm : FinPermutation n))).length +
      (canonicalReducedWord w).length = n * (n - 1) := by
  rw [canonicalReducedWord_length, canonicalReducedWord_length, canonicalReducedWord_length]
  have hu := length_trans_revPerm_add u
  have hv := length_trans_revPerm_add v
  have hlongest := two_mul_length_revPerm n
  omega

end Schubert.FinPermutation
