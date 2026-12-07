import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.ColumnGrid
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.FactorAddresses

/-! # Register addresses for the padded Toeplitz matrices -/

namespace PolynomialSystems.Berkowitz

open RelativizedClasses Matrix

/-- Keep the leading square of a packed matrix. -/
def restrictMatrixWord {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q) :
    Matrix (Fin n) (Fin n) (ZMod (2 ^ (2 ^ q))) :=
  A.submatrix (Fin.castLE hn) (Fin.castLE hn)

private theorem powerWidth_eq (q : ℕ) : 2 ^ q - 1 + 1 = 2 ^ q :=
  Nat.sub_add_cancel (Nat.one_le_of_lt (Nat.two_pow_pos _))

/-- The mathematical Toeplitz step in the packed matrix width. -/
noncomputable def packedToeplitzFactor {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q)
    (r : ℕ) : MatrixWord q :=
  (indexedToeplitzFactor (2 ^ q - 1) (restrictMatrixWord A hn) r).submatrix
    (Fin.cast (powerWidth_eq q).symm) (Fin.cast (powerWidth_eq q).symm)

/-- Read a padded Toeplitz factor from the negated column register bank. -/
def toeplitzFactorGate (q n r : ℕ) (i j bit : Fin (2 ^ q)) : AddressedGate :=
  let N := 2 ^ q
  let width := (wordSubtractSchedule q).width
  if r < n then
    if i.val < n + 1 - r ∧ j.val < n - r ∧ j.val ≤ i.val then
      if i.val = j.val then .constant (modularBit 1 bit)
      else .copy ((r * N + (i.val - j.val)) * width + bit.val)
    else .constant false
  else if r = n then
    if i.val = 0 ∧ j.val = 0 then .constant (modularBit 1 bit) else .constant false
  else .constant (modularBit ((1 : MatrixWord q) i j) bit)

private theorem column_modularBit_of_positive {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q)
    (r : Fin n) (e : Fin (2 ^ q)) (he : 0 < e.val) (bit : Fin (2 ^ q)) :
    modularBit (-unsignedColumnEntry A hn (Fin.castLE hn r) e) bit =
    modularBit (column ((restrictMatrixWord A hn) r r)
      (indexedPrincipalRow (restrictMatrixWord A hn) le_rfl r)
      (indexedPrincipalColumn (restrictMatrixWord A hn) le_rfl r)
      (indexedPrincipalTail (restrictMatrixWord A hn) le_rfl r) e.val) bit := by
  have h : ¬e.val = 0 := Nat.ne_of_gt he
  unfold unsignedColumnEntry
  simp only [Fin.val_castLE, dite_eq_left r.isLt, ite_eq_right h]
  by_cases h₁ : e.val = 1
  · rw [ite_eq_left h₁, h₁, column]
    rfl
  · rw [ite_eq_right h₁]
    have heq : e.val = e.val - 2 + 2 := by omega
    conv_rhs => rw [heq, column]
    congr 2

/-- All Toeplitz operands exposed by the wire directory have their stated values. -/
theorem toeplitzFactorGate_eval {q n : ℕ} (A : MatrixWord q) (hn : n ≤ 2 ^ q)
    (r : ℕ) (i j bit : Fin (2 ^ q)) :
    (toeplitzFactorGate q n r i j bit).eval
      ((berkowitzColumnGrid q n).contents (matrixWordBits A) (berkowitzColumnGrid q n).depth) =
      modularBit (packedToeplitzFactor A hn r i j) bit := by
  simp only [toeplitzFactorGate, packedToeplitzFactor, Matrix.submatrix_apply,
    indexedToeplitzFactor]
  by_cases hr : r < n
  · simp only [ite_eq_left hr, dite_eq_left hr, zeroPadded, Matrix.of_apply, Fin.val_cast]
    have hi : n - (r + 1) + 2 = n + 1 - r := by omega
    have hj : n - (r + 1) + 1 = n - r := by omega
    by_cases hI : i.val < n + 1 - r
    · by_cases hJ : j.val < n - r
      · simp only [hi, hj, hI, hJ, true_and, dite_true, toeplitz]
        by_cases h : j.val ≤ i.val
        · rw [ite_eq_left h, ite_eq_left h]
          by_cases hEq : i.val = j.val
          · rw [ite_eq_left hEq, AddressedGate.eval, Nat.sub_eq_zero_of_le hEq.le, column]
          · rw [ite_eq_right hEq, AddressedGate.eval]
            let R : Fin n := ⟨r, hr⟩
            let e : Fin (2 ^ q) := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
            change _ = modularBit (column ((restrictMatrixWord A hn) R R)
              (indexedPrincipalRow (restrictMatrixWord A hn) le_rfl R)
              (indexedPrincipalColumn (restrictMatrixWord A hn) le_rfl R)
              (indexedPrincipalTail (restrictMatrixWord A hn) le_rfl R) e.val) bit
            exact (berkowitzColumnGrid_contents A hn (Fin.castLE hn R) e bit).trans
              (column_modularBit_of_positive A hn R e (by dsimp [e]; omega) bit)
        · simp only [ite_eq_right h, AddressedGate.eval, modularBit, ZMod.val_zero,
          Nat.zero_testBit]
      · simp only [hi, hj, hI, hJ, true_and, false_and, ite_false, dite_true, dite_false,
          AddressedGate.eval, modularBit, ZMod.val_zero, Nat.zero_testBit]
    · simp only [hi, hI, false_and, ite_false, dite_false, AddressedGate.eval,
        modularBit, ZMod.val_zero, Nat.zero_testBit]
  · simp only [ite_eq_right hr, dite_eq_right hr]
    by_cases h : r = n
    · simp only [ite_eq_left h, zeroPadded, Matrix.of_apply, Fin.val_cast, Nat.lt_one_iff]
      by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0 <;>
        simp [hi, hj, AddressedGate.eval, modularBit]
    · simp only [ite_eq_right h, AddressedGate.eval]
      by_cases hi : i = j
      · subst j
        simp
      · have hCast : Fin.cast (powerWidth_eq q).symm i ≠ Fin.cast (powerWidth_eq q).symm j :=
          fun h' => hi (Fin.ext (congrArg (fun x : Fin (2 ^ q - 1 + 1) => x.val) h'))
        simp only [Matrix.one_apply, ite_eq_right hi, ite_eq_right hCast]

end PolynomialSystems.Berkowitz
