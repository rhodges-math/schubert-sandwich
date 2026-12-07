import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.IndexedMoments

/-! # Wire addresses for each principal-tail moment factor -/

namespace PolynomialSystems.Berkowitz

open RelativizedClasses Matrix

private def matrixCopyGate (q row col bit : ℕ) : AddressedGate :=
  .copy ((row * 2 ^ q + col) * 2 ^ q + bit)

private theorem modularBit_zero {W : ℕ} (bit : Fin W) : modularBit (0 : ZMod (2 ^ W)) bit
    = false := by
  simp [modularBit]

private theorem matrixCopyGate_eval {q : ℕ} (A : MatrixWord q) (row col bit : Fin (2 ^ q)) :
    (matrixCopyGate q row.val col.val bit.val).eval
      ((bitSource (matrixBitWidth q)).contents (matrixWordBits A) 0) = modularBit (A row
        col) bit := by
  change (bitSource (matrixBitWidth q)).contents (matrixWordBits A) 0 (matrixTerm row col
    bit).val = _
  rw [bitSource_contents, matrixWordBits_term]

/-- The row, tail, column, and identity operands have arithmetic wire addresses. -/
def momentFactorBitGate (q n r k factor : ℕ) (i j bit : Fin (2 ^ q)) : AddressedGate :=
  let tailWidth := n - (r + 1)
  if factor = 0 then
    if i.val < 1 then
      if j.val < tailWidth then matrixCopyGate q r (r + 1 + j.val) bit.val else .constant false
    else .constant false
  else if factor ≤ k then
    if i.val < tailWidth then
      if j.val < tailWidth then matrixCopyGate q (r + 1 + i.val) (r + 1 + j.val) bit.val else
        .constant false
    else .constant false
  else if factor = k + 1 then
    if i.val < tailWidth then
      if j.val < 1 then matrixCopyGate q (r + 1 + i.val) r bit.val else .constant false
    else .constant false
  else .constant (modularBit ((1 : MatrixWord q) i j) bit)

/-- At every valid position the addressed gate reads the exact padded factor bit. -/
theorem momentFactorBitGate_eval {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q)
    (r : Fin n) (k factor : ℕ) (i j bit : Fin (2 ^ q)) :
    (momentFactorBitGate q n r.val k factor i j bit).eval
      ((bitSource (matrixBitWidth q)).contents (matrixWordBits A) 0) =
      modularBit (indexedMomentFactors A hn r k factor i j) bit := by
  have hr : r.val < n := r.isLt
  simp only [momentFactorBitGate, indexedMomentFactors, momentFactors]
  by_cases h₀ : factor = 0
  · simp only [ite_eq_left h₀]
    unfold zeroPadded
    by_cases hi : i.val < 1
    · by_cases hj : j.val < n - (r.val + 1)
      · have h : r.val + 1 + j.val < 2 ^ q := by omega
        simp only [ite_eq_left hi, ite_eq_left hj, Matrix.of_apply, dite_eq_left hi,
          dite_eq_left hj,
          indexedPrincipalRow]
        exact matrixCopyGate_eval A (Fin.castLE hn r) ⟨_, h⟩ bit
      · simp only [ite_eq_left hi, ite_eq_right hj, Matrix.of_apply, dite_eq_left hi,
        dite_eq_right hj,
          AddressedGate.eval, modularBit_zero]
    · simp only [ite_eq_right hi, Matrix.of_apply, dite_eq_right hi, AddressedGate.eval,
      modularBit_zero]
  · simp only [ite_eq_right h₀]
    by_cases hK : factor ≤ k
    · simp only [ite_eq_left hK]
      unfold zeroPadded
      by_cases hi : i.val < n - (r.val + 1)
      · by_cases hj : j.val < n - (r.val + 1)
        · have hI : r.val + 1 + i.val < 2 ^ q := by omega
          have hJ : r.val + 1 + j.val < 2 ^ q := by omega
          simp only [ite_eq_left hi, ite_eq_left hj, Matrix.of_apply, dite_eq_left hi,
            dite_eq_left hj,
            indexedPrincipalTail, Matrix.submatrix_apply]
          exact matrixCopyGate_eval A ⟨_, hI⟩ ⟨_, hJ⟩ bit
        · simp only [ite_eq_left hi, ite_eq_right hj, Matrix.of_apply, dite_eq_left hi,
          dite_eq_right hj,
            AddressedGate.eval, modularBit_zero]
      · simp only [ite_eq_right hi, Matrix.of_apply, dite_eq_right hi, AddressedGate.eval,
        modularBit_zero]
    · simp only [ite_eq_right hK]
      by_cases h : factor = k + 1
      · simp only [ite_eq_left h]
        unfold zeroPadded
        by_cases hi : i.val < n - (r.val + 1)
        · by_cases hj : j.val < 1
          · have hI : r.val + 1 + i.val < 2 ^ q := by omega
            simp only [ite_eq_left hi, ite_eq_left hj, Matrix.of_apply, dite_eq_left hi,
              dite_eq_left hj,
              indexedPrincipalColumn]
            exact matrixCopyGate_eval A ⟨_, hI⟩ (Fin.castLE hn r) bit
          · simp only [ite_eq_left hi, ite_eq_right hj, Matrix.of_apply, dite_eq_left hi,
            dite_eq_right hj,
              AddressedGate.eval, modularBit_zero]
        · simp only [ite_eq_right hi, Matrix.of_apply, dite_eq_right hi, AddressedGate.eval,
          modularBit_zero]
      · simp only [ite_eq_right h, AddressedGate.eval]

end PolynomialSystems.Berkowitz
