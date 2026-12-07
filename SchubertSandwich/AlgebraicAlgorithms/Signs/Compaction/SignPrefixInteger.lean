import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignPrefixRankMasks
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.MomentCompression
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GramRank

/-! # The masked-prefix rank circuit returns the rational rank -/

namespace RelativizedClasses

open Matrix Polynomial PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Zero the empty columns and all rows outside the selected prefix. -/
def integerSignPrefix {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (keep : Fin m → Bool) (k : ℕ) :
    Matrix (Fin m) (Fin m) ℤ :=
  Matrix.of fun i j => if i.val < k ∧ keep j = true then A i j else 0

/-- Keeping the selected columns of a row prefix preserves the bound on the absolute values of the
entries. -/
theorem integerSignPrefix_natAbs_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℤ) (keep : Fin m → Bool)
    (k W : ℕ) (h : ∀ i j, (A i j).natAbs ≤ 2 ^ W) (i j : Fin m) :
    (integerSignPrefix A keep k i j).natAbs ≤ 2 ^ W := by
  simp only [integerSignPrefix, Matrix.of_apply]
  split
  · exact h i j
  · exact Nat.zero_le _

private theorem zeroPadded_transpose {K : Type*} [Semiring K] {m n N : ℕ}
    (A : Matrix (Fin m) (Fin n) K) :
    (PolynomialSystems.Berkowitz.zeroPadded N A).transpose = PolynomialSystems.Berkowitz.zeroPadded
      N A.transpose := by
  ext i j
  by_cases hx : i.val < n <;> by_cases hy : j.val < m <;>
    simp only [Matrix.transpose_apply, PolynomialSystems.Berkowitz.zeroPadded, Matrix.of_apply, hx,
      hy, dite_true, dite_false]

private theorem signPrefixMatrix_integer {q m : ℕ} (h : m ≤ 2 ^ q)
    (A : Matrix (Fin m) (Fin m) ℤ) (keep : Fin (2 ^ q) → Bool) (k : Fin (2 ^ q)) :
    signPrefixMatrix m k.val (integerMatrixWord h A) keep =
      PolynomialSystems.Berkowitz.zeroPadded (2 ^ q) ((integerSignPrefix A (keep ∘ Fin.castLE
        h) k.val).map
        (Int.castRingHom (Word q))) := by
  ext i j
  simp only [signPrefixMatrix, integerMatrixWord, PolynomialSystems.Berkowitz.zeroPadded,
    Matrix.map_apply,
    Matrix.of_apply, PolynomialSystems.MatrixPadding.identityPad]
  by_cases hi : i.val < m
  · by_cases hj : j.val < m
    · simp only [hi, hj, true_and, dite_true, integerSignPrefix, Matrix.of_apply,
      Function.comp_apply]
      let a := A ⟨i.val, hi⟩ ⟨j.val, hj⟩
      change (if i.val < k.val ∧ keep j = true then (a : Word q) else 0) =
        ((if i.val < k.val ∧ keep j = true then a else 0 : ℤ) : Word q)
      split
      · rfl
      · exact (Int.cast_zero : ((0 : ℤ) : Word q) = 0).symm
    · simp only [hj, false_and, and_false, ite_false, dite_false, hi, dite_true]
  · simp only [hi, false_and, ite_false, dite_false]

/-- The word-valued prefix Gram matrix is the integer Gram matrix reduced modulo the word
modulus. -/
theorem signPrefixGramMatrix_integer {q m : ℕ} (h : m ≤ 2 ^ q)
    (A : Matrix (Fin m) (Fin m) ℤ) (keep : Fin (2 ^ q) → Bool) (k : Fin (2 ^ q)) :
    let B := integerSignPrefix A (keep ∘ Fin.castLE h) k.val
    signPrefixGramMatrix h (integerMatrixWord h A) keep k =
      (B.transpose * B).map (Int.castRingHom (Word q)) := by
  intro B
  change PolynomialSystems.Berkowitz.restrictMatrixWord ((signPrefixMatrix m k.val
    (integerMatrixWord h A) keep).transpose
    * signPrefixMatrix m k.val (integerMatrixWord h A) keep) h = _
  rw [signPrefixMatrix_integer h, zeroPadded_transpose, PolynomialSystems.Berkowitz.zeroPadded_mul
    _ _ h,
    ← Matrix.transpose_map, ← Matrix.map_mul]
  ext i j
  simp only [PolynomialSystems.Berkowitz.restrictMatrixWord, PolynomialSystems.Berkowitz.zeroPadded,
    Matrix.submatrix_apply,
    Matrix.of_apply, Fin.val_castLE, i.isLt, j.isLt, dite_true]
  rfl

private theorem matrixCharpolyRev_map {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (f : R →+* S) :
    (M.map f).charpolyRev = M.charpolyRev.map f := by
  ext j
  rw [Polynomial.coeff_map]
  by_cases hj : j ≤ n
  · rw [PolynomialSystems.Berkowitz.revCoeff_eq _ hj, PolynomialSystems.Berkowitz.revCoeff_eq _ hj,
    Matrix.charpoly_map, Polynomial.coeff_map]
  · have h₁ := (PolynomialSystems.Berkowitz.revDegree_le (M.map f)).trans_lt (Nat.lt_of_not_ge hj)
    have h₂ := (PolynomialSystems.Berkowitz.revDegree_le M).trans_lt (Nat.lt_of_not_ge hj)
    rw [coeff_eq_zero_of_natDegree_lt h₁, coeff_eq_zero_of_natDegree_lt h₂, map_zero]

private theorem natDegree_wordMap_eq {q : ℕ} (p : Polynomial ℤ)
    (h : signedWordFits (2 ^ q) p.leadingCoeff) :
    (p.map (Int.castRingHom (Word q))).natDegree = p.natDegree := by
  by_cases hp : p = 0
  · simp only [hp, Polynomial.map_zero, natDegree_zero]
  apply le_antisymm Polynomial.natDegree_map_le
  apply le_natDegree_of_ne_zero
  rw [coeff_map, coeff_natDegree, Int.coe_castRingHom]
  exact (not_congr (intCast_word_eq_zero (Nat.two_pow_pos q) h)).mpr (leadingCoeff_ne_zero.mpr hp)

/-- The output mask uses rational rank whenever no characteristic coefficient wraps. -/
theorem signPrefixRankMasks_integer {q m : ℕ} (h : m + 1 ≤ 2 ^ q)
    (A : Matrix (Fin m) (Fin m) ℤ) (keep : Fin (2 ^ q) → Bool) (k degree : Fin (2 ^ q))
    (hfit : let B := integerSignPrefix A (keep ∘ Fin.castLE ((Nat.le_succ m).trans h)) k.val
      signedWordFits (2 ^ q) (B.transpose * B).charpolyRev.leadingCoeff) :
    let hm := (Nat.le_succ m).trans h
    let B := integerSignPrefix A (keep ∘ Fin.castLE hm) k.val
    (signPrefixRankMasks q m).contents (signPrefixInputs (integerMatrixWord hm A) keep)
      (signPrefixRankMasks q m).depth (k.val * (parallelDegreeMask q).width + degree.val) =
    decide (degree.val = (B.map (Int.castRingHom ℚ)).rank) := by
  intro hm B
  rw [signPrefixRankMasks_bit h, signPrefixGramMatrix_integer hm, matrixCharpolyRev_map,
    natDegree_wordMap_eq _ hfit, integerGram_reversedDegree]

end RelativizedClasses
