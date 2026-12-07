import SchubertSandwich.CompactIncidence.BruhatFactorization

/-! # Ascending Bruhat multiplication and nonzero adjacent rotations -/

noncomputable section

namespace CompactIncidence

open Schubert.FinPermutation SchubertIntersections
open scoped Pointwise

/-- Complex ascending double-cell multiplication, with every nonzero disk rotation
in its indicated simple double cell. -/
theorem springerMultiplication_spec :
    (∀ (n : ℕ), 2 ≤ n → ∀ (w : Equiv.Perm (Fin n)) (a : AdjacentPosition n),
      length (rightAdjacentSwap w a) = length w + 1 →
        (borelDoubleCell (K := ℂ) w) * borelDoubleCell (adjacentTransposition a) =
          borelDoubleCell (rightAdjacentSwap w a)) ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ (a : Fin (n - 1)) (z : ℂ), z ≠ 0 →
      diskRotation a z ∈ borelDoubleCell (adjacentTransposition (adjacentPositionOfIndex a)) := by
  constructor
  · intro n _ w a ha
    exact springer_mul_length w a ha
  · intro n _ a z hz
    exact diskRotation_mem_borelDoubleCell a hz

end CompactIncidence
