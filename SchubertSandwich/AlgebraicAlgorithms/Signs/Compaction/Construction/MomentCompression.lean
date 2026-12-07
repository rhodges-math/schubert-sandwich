import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignCramerFlags
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.SignCompression

/-! # A circuit reads the occupied sign patterns from integer moments -/

namespace RelativizedClasses

open PolynomialSystems Matrix Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The inactive rows of the padded vector contain no moment. -/
def paddedSignMoments {q m : ℕ} (b : Fin m → ℤ) (i : Fin (2 ^ q)) : Word q :=
  if h : i.val < m then b ⟨i.val, h⟩ else 0

/-- Restricting the identity-padded integer matrix word recovers the original matrix reduced modulo
the word modulus. -/
theorem restrict_signCramerInputs {q m : ℕ} (h : m ≤ 2 ^ q) (A : Matrix (Fin m) (Fin m) ℤ) :
    PolynomialSystems.Berkowitz.restrictMatrixWord (integerMatrixWord h A) h = A.map
      (Int.castRingHom (Word q)) := by
  ext i j
  simp only [PolynomialSystems.Berkowitz.restrictMatrixWord, Matrix.submatrix_apply,
    integerMatrixWord,
    Matrix.map_apply, PolynomialSystems.MatrixPadding.identityPad, Fin.val_castLE, i.isLt,
      j.isLt, dite_true]

/-- When the integer Cramer numerators fit the signed words, the flags detect exactly their nonzero
values and clear the padded slots. -/
theorem signCramerFlags_integer {q m : ℕ} (h : m + 1 ≤ 2 ^ q)
    (A : Matrix (Fin m) (Fin m) ℤ) (b : Fin m → ℤ)
    (bound : ∀ i, signedWordFits (2 ^ q) (A.cramer b i)) (i : Fin (2 ^ q)) :
    let hm := (Nat.le_succ m).trans h
    (signCramerFlags q m).circuit.eval
      (signCramerInputs (integerMatrixWord hm A) (paddedSignMoments b)) i =
    if hi : i.val < m then decide (A.cramer b ⟨i.val, hi⟩ ≠ 0) else false := by
  intro hm
  rw [signCramerFlags_eval h, restrict_signCramerInputs hm]
  by_cases hi : i.val < m
  · rw [dite_eq_left hi, dite_eq_left hi]
    let j : Fin m := ⟨i.val, hi⟩
    let f := Int.castRingHom (Word q)
    have hb : (fun k : Fin m => paddedSignMoments (q := q) b (k.castLE hm)) = f ∘ b := by
      funext k
      simp only [paddedSignMoments, Fin.val_castLE, k.isLt, dite_true, Function.comp_apply]
      rfl
    have he : (A.map f).cramer (f ∘ b) j = f (A.cramer b j) := by
      rw [Matrix.cramer_apply, Matrix.cramer_apply, RingHom.map_det, RingHom.mapMatrix_apply,
        Matrix.map_updateCol]
    change (decide ((A.map f).cramer _ j ≠ 0)) = _
    rw [hb, he]
    exact Bool.eq_iff_iff.mpr (by
      simp only [decide_eq_true_eq]
      exact not_congr (intCast_word_eq_zero (Nat.two_pow_pos q) (bound j)))
  · rw [dite_eq_right hi, dite_eq_right hi]

end RelativizedClasses
