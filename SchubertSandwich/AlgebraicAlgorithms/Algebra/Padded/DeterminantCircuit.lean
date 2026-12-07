import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.DetSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.IdentityPaddedDeterminant
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity
import SchubertSandwich.LinearProgramming.Matrix.HadamardBound

/-! # Signed determinant words of integer matrices with ambient identity padding -/

namespace RelativizedClasses

open Matrix

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Embed an integer matrix in the leading square of a modular input frame. -/
def integerMatrixWord {q n : ℕ} (h : n ≤ 2 ^ q) (A : Matrix (Fin n) (Fin n) ℤ) :
    MatrixWord q :=
  (PolynomialSystems.MatrixPadding.identityPad h A).map (Int.castRingHom (Word q))

private theorem restrict_integerMatrixWord {q n size : ℕ} (h : n ≤ size) (hw : size ≤ 2 ^ q)
    (A : Matrix (Fin n) (Fin n) ℤ) :
    PolynomialSystems.Berkowitz.restrictMatrixWord (integerMatrixWord (h.trans hw) A) hw =
      (PolynomialSystems.MatrixPadding.identityPad h A).map (Int.castRingHom (Word q)) := by
  apply Matrix.ext
  intro i j
  have e : (Fin.castLE hw i = Fin.castLE hw j) ↔ i = j :=
    ⟨fun h => Fin.ext (congrArg (fun k : Fin (2 ^ q) => k.val) h), congrArg (Fin.castLE hw)⟩
  simp only [PolynomialSystems.Berkowitz.restrictMatrixWord, integerMatrixWord,
    Matrix.submatrix_apply, Matrix.map_apply,
    PolynomialSystems.MatrixPadding.identityPad, Fin.val_castLE, e]

/-- The common padded dimension preserves the signed determinant's modular word. -/
theorem integerDeterminantSchedule_contents {q n size : ℕ} (h : n ≤ size) (hw : size + 1 ≤ 2 ^ q)
    (A : Matrix (Fin n) (Fin n) ℤ) (bit : Fin (2 ^ q)) :
    (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q size).contents
      (matrixWordBits (integerMatrixWord (h.trans (Nat.le_succ _ |>.trans hw)) A))
      (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q size).depth bit.val =
    modularBit (A.det : Word q) bit := by
  rw [PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule_contents _ hw,
    restrict_integerMatrixWord h]
  change modularBit ((Int.castRingHom (Word q)).mapMatrix
    (PolynomialSystems.MatrixPadding.identityPad h A)).det bit = _
  rw [← RingHom.map_det, PolynomialSystems.MatrixPadding.det_identityPad]
  rfl

/-- A polynomial bound on entry sizes gives a polynomial signed capacity for the determinant. -/
theorem intDeterminant_fits {q n bound : ℕ} (hwidth : (n + bound) * n + 1 < 2 ^ q)
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, |A i j| ≤ (2 : ℤ) ^ bound) :
    signedWordFits (2 ^ q) A.det := by
  apply signedWordFits_of_abs_le hwidth
  have hn : (n : ℤ) ≤ (2 : ℤ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  refine (LinearProgramming.abs_int_det_le_pow A _ (by positivity) hA).trans ?_
  rw [pow_mul (2 : ℤ) (n + bound) n, pow_add (2 : ℤ) n bound]
  have hm : 0 ≤ (2 : ℤ) ^ bound := by positivity
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) hm) (mul_le_mul_of_nonneg_right hn hm) n

end RelativizedClasses
