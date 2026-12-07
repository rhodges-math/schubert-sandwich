import SchubertSandwich.Permanents.WeightedEncoding

/-! # Reading unsigned matrix encodings

The two unary metadata fields round-trip exactly. Every entry word recovers its natural
value modulo the common power of two; entries within that width therefore round-trip.
-/

namespace Permanents

open Complexity Encodings LinearProgramming

/-- The encoded unary order is read exactly. -/
theorem weightedOrder_code (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) :
    weightedOrder (weightedMatrixCode n W A) = n := by
  simp only [weightedOrder, weightedMatrixCode, packWeightedWords, pairFst_pair,
    List.length_replicate]

/-- The encoded unary entry width is read exactly. -/
theorem weightedWidth_code (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ) :
    weightedWidth (weightedMatrixCode n W A) = W := by
  simp only [weightedWidth, weightedMatrixCode, packWeightedWords, pairSnd_pair, pairFst_pair,
    List.length_replicate]

/-- A finite matrix entry is stored at its row-major signed residue word. -/
theorem weightedWordAt_code {n : ℕ} (W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (i j : Fin n) : weightedWordAt (weightedMatrixCode n W A) i.val j.val =
      word W (A i j : ℤ) := by
  let k := finProdFinEquiv (i, j)
  have hk : k.val = i.val * n + j.val := by
    change j.val + n * i.val = _
    ac_rfl
  have hlt : i.val * n + j.val < n * n := hk ▸ k.isLt
  dsimp only [weightedWordAt, weightedBody]
  rw [weightedWidth_code, weightedOrder_code]
  simp only [weightedMatrixCode, packWeightedWords, pairSnd_pair]
  rw [blockOf_vecStr hlt, dite_eq_left hlt]
  congr 1
  have hp : finProdFinEquiv.symm (⟨i.val * n + j.val, hlt⟩ : Fin (n * n)) = (i, j) := by
    apply finProdFinEquiv.injective
    simp only [Equiv.apply_symm_apply]
    exact Fin.ext hk.symm
  rw [hp]

/-- Reading a nonnegative entry produces its residue modulo the entry width. -/
theorem weightedEntry_code_mod {n : ℕ} (W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (i j : Fin n) : weightedEntry (weightedMatrixCode n W A) i.val j.val =
      A i j % 2 ^ W := by
  rw [weightedEntry, weightedWordAt_code, binValLE_word, residue_natCast]

/-- Every entry smaller than the common power of two is recovered exactly. -/
theorem weightedEntry_code {n : ℕ} (W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (hA : ∀ i j, A i j < 2 ^ W) (i j : Fin n) :
    weightedEntry (weightedMatrixCode n W A) i.val j.val = A i j := by
  rw [weightedEntry_code_mod, Nat.mod_eq_of_lt (hA i j)]

end Permanents
