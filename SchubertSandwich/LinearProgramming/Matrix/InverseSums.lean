import SchubertSandwich.LinearProgramming.Matrix.InverseWords

/-!
# Uniform inverse row sums and vector actions

The total inverse outputs give polynomial-time absolute row sums and matrix-vector
numerators. On every accepted matrix these are the canonical integer conditioning data.
-/

namespace LinearProgramming

open Complexity

/-- An absolute row sum of the total inverse numerators. -/
def safeInverseRowSum (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (i : ℕ) : ℤ :=
  ∑ j : Fin d, |safeInverseNum B d D i j|

/-- The total inverse numerator matrix applied to an integer vector. -/
def safeInverseMulVecNum (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (X : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j : Fin d, safeInverseNum B d D i j * X j

/-- Regular inputs preserve the canonical absolute inverse row sums. -/
theorem safeInverseRowSum_of_regular (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (i : ℕ)
    (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0) :
    safeInverseRowSum B d D i = inverseRowSum B d D i := by
  apply Finset.sum_congr rfl
  intro j _
  rw [safeInverseNum_of_regular B d D i j hB j.isLt]

/-- Regular inputs preserve the canonical integer inverse-vector action. -/
theorem safeInverseMulVecNum_of_regular (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ)
    (X : ℕ → ℤ) (i : ℕ) (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0) :
    safeInverseMulVecNum B d D X i = inverseMulVecNum B d D X i := by
  apply Finset.sum_congr rfl
  intro j _
  rw [safeInverseNum_of_regular B d D i j hB j.isLt]

/-- Safe absolute inverse-row sums retain the canonical binary magnitude budget. -/
theorem safeInverseRowSum_abs_le {B : ℕ → ℕ → ℤ} {d u v : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (i : ℕ) :
    |safeInverseRowSum B d D i| ≤ (2 : ℤ) ^ (v + 2 * d + inverseMinorExp d u + u) := by
  by_cases hregular : (Matrix.of fun a b : Fin d => B a b).det ≠ 0
  · rw [safeInverseRowSum_of_regular B d D i hregular]
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    exact inverseRowSum_le_two_pow hB D hD i
  · simp only [safeInverseRowSum, safeInverseNum, hregular, false_and, ite_false,
      abs_zero, Finset.sum_const_zero]
    positivity

/-- Safe inverse-vector action numerators retain the canonical binary magnitude budget. -/
theorem safeInverseMulVecNum_abs_le {B : ℕ → ℕ → ℤ} {d u v x : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (X : ℕ → ℤ) (hX : ∀ j < d, |X j| ≤ (2 : ℤ) ^ x)
    (i : ℕ) :
    |safeInverseMulVecNum B d D X i| ≤
      (2 : ℤ) ^ (v + 2 * d + inverseMinorExp d u + u + x) := by
  by_cases hregular : (Matrix.of fun a b : Fin d => B a b).det ≠ 0
  · rw [safeInverseMulVecNum_of_regular B d D X i hregular]
    exact inverseMulVecNum_le_two_pow hB D hD X hX i
  · simp only [safeInverseMulVecNum, safeInverseNum, hregular, false_and, ite_false,
      zero_mul, Finset.sum_const_zero, abs_zero]
    positivity


/-- Inverse-vector actions fit when the working width also contains the vector bit budget. -/
theorem safeInverseMulVecNum_fits {B : ℕ → ℕ → ℤ} {d u v x W : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (X : ℕ → ℤ) (hX : ∀ j < d, |X j| ≤ (2 : ℤ) ^ x)
    (hwidth : inverseWordWidth d u v + x ≤ W) (i : ℕ) :
    Fits W (safeInverseMulVecNum B d D X i) := by
  by_cases hregular : (Matrix.of fun a b : Fin d => B a b).det ≠ 0
  · rw [safeInverseMulVecNum_of_regular B d D X i hregular]
    apply fits_of_abs_le_two_pow (inverseMulVecNum_le_two_pow hB D hD X hX i)
    unfold inverseWordWidth at hwidth
    omega
  · have hz : safeInverseMulVecNum B d D X i = 0 := by
      unfold safeInverseMulVecNum
      apply Finset.sum_eq_zero
      intro j _
      simp only [safeInverseNum, hregular, false_and, ite_false, zero_mul]
    rw [hz]
    exact fits_zero W

/-- Absolute row sums have uniform polynomial-time signed-word outputs. -/
theorem safeInverseRowSum_wordFn {W D U V I : List Bool → ℕ} {Scale : List Bool → ℤ}
    {B : List Bool → ℕ → ℕ → ℤ} {X : List Bool → List Bool}
    (hW : UnaryFn W) (hD : UnaryFn D) (hI : UnaryFn I) (hScale : WordFn W Scale)
    (hScaleBound : ∀ z, |Scale z| ≤ (2 : ℤ) ^ V z) (hX : X ∈ FP)
    (hrep : ∀ z, X z = matStr (W z) (B z) (D z) (D z))
    (hB : ∀ z a, a < D z → ∀ b, b < D z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hwidth : ∀ z, inverseWordWidth (D z) (U z) (V z) ≤ W z) :
    WordFn W fun z => safeInverseRowSum (B z) (D z) (Scale z) (I z) := by
  have hn := safeInverseNum_wordFn (hW.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP)
    (hI.comp pairFst_mem_FP) UnaryFn.idx (hScale.comp pairFst_mem_FP)
    (mem_FP_comp pairFst_mem_FP hX) (fun y => hrep (pairFst y))
    (fun y => hB (pairFst y)) (fun y => hwidth (pairFst y))
  have ha := hn.abs (fun y => safeInverseNum_fits (hB (pairFst y)) (Scale (pairFst y))
    (hScaleBound (pairFst y)) (hwidth (pairFst y)) (I (pairFst y)) (pairSnd y).length)
  exact (WordFn.sum hW hD ha).of_eq fun z =>
    (Fin.sum_univ_eq_sum_range (fun j => |safeInverseNum (B z) (D z) (Scale z) (I z) j|)
      (D z)).symm

/-- Inverse-vector action numerators have uniform polynomial-time signed-word outputs. -/
theorem safeInverseMulVecNum_wordFn {W D U V I : List Bool → ℕ}
    {Scale : List Bool → ℤ} {B : List Bool → ℕ → ℕ → ℤ}
    {X : List Bool → List Bool} {Vector : List Bool → ℕ → ℤ}
    (hW : UnaryFn W) (hD : UnaryFn D) (hI : UnaryFn I) (hScale : WordFn W Scale)
    (hX : X ∈ FP) (hrep : ∀ z, X z = matStr (W z) (B z) (D z) (D z))
    (hB : ∀ z a, a < D z → ∀ b, b < D z → |B z a b| ≤ (2 : ℤ) ^ U z)
    (hwidth : ∀ z, inverseWordWidth (D z) (U z) (V z) ≤ W z)
    (hVector : WordFn (fun y => W (pairFst y)) fun y =>
      Vector (pairFst y) (pairSnd y).length) :
    WordFn W fun z => safeInverseMulVecNum (B z) (D z) (Scale z) (Vector z) (I z) := by
  have hn := safeInverseNum_wordFn (hW.comp pairFst_mem_FP) (hD.comp pairFst_mem_FP)
    (hI.comp pairFst_mem_FP) UnaryFn.idx (hScale.comp pairFst_mem_FP)
    (mem_FP_comp pairFst_mem_FP hX) (fun y => hrep (pairFst y))
    (fun y => hB (pairFst y)) (fun y => hwidth (pairFst y))
  exact (WordFn.sum hW hD (hn.mul hVector)).of_eq fun z =>
    (Fin.sum_univ_eq_sum_range (fun j =>
      safeInverseNum (B z) (D z) (Scale z) (I z) j * Vector z j) (D z)).symm

end LinearProgramming
