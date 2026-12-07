import SchubertSandwich.CompactIncidence.IncidenceMap
import SchubertSandwich.FlagVarieties.TypeA.Permutations.CanonicalWords
import SchubertSandwich.FlagVarieties.TypeA.Permutations.BalancedWordLengths
import Mathlib.Data.Matrix.PEquiv
import Mathlib.Tactic.Ring

/-! # The canonical Schubert word data

The first two words represent `w₀u` and `w₀v`; the third represents `w`.
The permutation frame sends the standard column `e_j` to `e_(σ j)`.
-/

namespace CompactIncidence

open Schubert.FinPermutation

/-- The permutation frame with column `j` equal to the standard vector at `σ j`. -/
noncomputable def permutationFrame {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  σ.symm.toPEquiv.toMatrix

/-- A permutation frame has its unique nonzero column entry at the image of its index. -/
theorem permutationFrame_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    permutationFrame σ i j = if i = σ j then 1 else 0 := by
  simp [permutationFrame, Equiv.eq_symm_apply, eq_comm]

/-- Left multiplication by a permutation frame selects its inverse-permuted row. -/
theorem permutationFrame_mul_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (permutationFrame σ * M) i j = M (σ.symm i) j := by
  classical
  have heq (k : Fin n) : i = σ k ↔ σ.symm i = k := (σ.symm_apply_eq).symm
  simp [Matrix.mul_apply, permutationFrame_apply, heq]

/-- Left multiplication by an adjoint permutation frame selects its directly permuted row. -/
theorem permutationFrame_star_mul_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (star (permutationFrame σ) * M) i j = M (σ i) j := by
  classical
  simp [Matrix.mul_apply, Matrix.star_apply, permutationFrame_apply]

/-- Every permutation frame is unitary. -/
theorem permutationFrame_mem_unitaryGroup {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    permutationFrame σ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change σ.symm.toPEquiv.toMatrix * star (permutationFrame σ) = 1
  rw [PEquiv.toMatrix_toPEquiv_mul]
  ext i j
  simp [Matrix.submatrix_apply, Matrix.star_apply, permutationFrame_apply,
    Matrix.one_apply, eq_comm]

/-- The fixed frame `P_u⁻¹ P_w₀` in the first Schubert translate. -/
noncomputable def incidenceRho {n : ℕ} (u : Equiv.Perm (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  star (permutationFrame u) * permutationFrame Fin.revPerm

/-- The first incidence frame selects the reversed image row, without an inverse lookup. -/
theorem incidenceRho_mul_apply {n : ℕ} (u : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (incidenceRho u * M) i j = M (Fin.revPerm (u i)) j := by
  rw [incidenceRho, Matrix.mul_assoc, permutationFrame_star_mul_apply,
    permutationFrame_mul_apply]
  rfl

/-- The fixed first-translate frame is unitary. -/
theorem incidenceRho_mem_unitaryGroup {n : ℕ} (u : Equiv.Perm (Fin n)) :
    incidenceRho u ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  Submonoid.mul_mem _ (Unitary.star_mem (permutationFrame_mem_unitaryGroup u))
    (permutationFrame_mem_unitaryGroup _)

/-- The three prescribed words obtained by reversing least-right-descent removal. -/
def schubertWords {n : ℕ} (u v w : Equiv.Perm (Fin n)) : IncidenceWords n where
  first := canonicalReducedWord (u.trans Fin.revPerm)
  second := canonicalReducedWord (v.trans Fin.revPerm)
  third := canonicalReducedWord w

/-- A balanced triple has exactly `n(n−1)` rotation occurrences. -/
theorem schubertWords_size {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    (schubertWords u v w).size = n * (n - 1) := by
  simpa only [IncidenceWords.size, schubertWords, Nat.add_assoc] using
    canonicalReducedWord_balanced_length u v w hbalanced

/-- The balanced polar source has `2n²` real coordinates, including all central phases. -/
theorem schubertWords_dimension {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    (schubertWords u v w).dimension = 2 * (n * n) := by
  rw [IncidenceWords.dimension, schubertWords_size u v w hbalanced]
  by_cases hn : n = 0
  · subst n
    rfl
  · have hnpositive : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    have hproduct : n * (n - 1) + n = n * n := by
      calc
        n * (n - 1) + n = n * ((n - 1) + 1) := by ring
        _ = n * n := by rw [Nat.sub_add_cancel hnpositive]
    omega

end CompactIncidence
