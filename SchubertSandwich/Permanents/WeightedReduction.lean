import SchubertSandwich.Permanents.WeightedCodeOriginal
import SchubertSandwich.Permanents.WeightedCodePrivate
import SchubertSandwich.Permanents.WeightedNetworkCount

/-! # Exact zero-one replacement of nonnegative binary weights

The executable row-major adjacency agrees entry by entry with the terminal binary
network. Its private-vertex contractions recover the nonnegative matrix permanent,
including empty matrices and zero-width encodings of the zero matrix.
-/

namespace Permanents

/-- The program's complete Boolean matrix is the terminal typed network under its enumeration. -/
theorem weightedCode_entries (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (row col : WeightedNetworkVertex n W (n * n)) :
    (if weightedGraphBit (weightedMatrixCode n W A)
      (weightedCodeEquiv n W A row).val (weightedCodeEquiv n W A col).val then 1 else 0 : ℕ) =
      weightedNetworkMatrix W (n * n) (le_refl _) A row col := by
  rcases row with i | ⟨edge, stage, part⟩ <;> rcases col with j | ⟨edge', stage', part'⟩
  · exact weightedCode_old_old n W A i j
  · exact weightedCode_old_private n W A i edge' stage' part'
  · exact weightedCode_private_old n W A edge stage part j
  · exact weightedCode_private_private n W A edge edge' stage stage' part part'

/-- The binary-weight replacement always writes a valid zero-one matrix code. -/
theorem weightedToZeroOne_valid (code : List Bool) :
    MatrixCodeValid (weightedToZeroOne code) := matrixCode_valid _

/-- The output order is the original order plus three vertices per entry digit. -/
theorem weightedToZeroOne_order (code : List Bool) :
    matrixOrder (weightedToZeroOne code) = weightedGraphOrder code := matrixOrder_matrixCode _

/-- Binary-weight replacement preserves the permanent when the width contains all entries. -/
theorem weightedToZeroOne_correct (n W : ℕ) (A : Matrix (Fin n) (Fin n) ℕ)
    (hfit : ∀ i j, A i j < 2 ^ W) :
    perm01 (weightedToZeroOne (weightedMatrixCode n W A)) = permanent A := by
  let code := weightedMatrixCode n W A
  let e := weightedCodeEquiv n W A
  let G : Matrix (Fin (weightedGraphOrder code)) (Fin (weightedGraphOrder code)) ℕ :=
    fun i j => if weightedGraphMatrix code i j then 1 else 0
  have hm : G.submatrix e e = weightedNetworkMatrix W (n * n) (le_refl _) A := by
    funext row col
    exact weightedCode_entries n W A row col
  change perm01 (matrixCode (weightedGraphMatrix code)) = permanent A
  rw [perm01_matrixCode]
  change permanent G = permanent A
  calc
    _ = permanent (G.submatrix e e) := (permanent_reindex G e e).symm
    _ = permanent (weightedNetworkMatrix W (n * n) (le_refl _) A) := congrArg permanent hm
    _ = _ := permanent_weightedNetworkMatrix W (n * n) (le_refl _) A hfit

end Permanents
