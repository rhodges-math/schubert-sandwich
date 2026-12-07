import SchubertSandwich.LinearProgramming.Matrix.RowReductionUniqueness

/-!
# Casting and rescaling first-free relations

Integer Gram borders commute with the rational embedding. Multiplication of the original
matrix by a nonzero scalar preserves the first dependent prefix and its normalized relation.
-/

open Matrix
open scoped BigOperators

namespace LinearProgramming

/-- Taking a row Gram entry commutes with the integer-to-rational embedding. -/
theorem gram_intCast (B : ℕ → ℕ → ℤ) (d a b : ℕ) :
    gram (fun i j => (B i j : ℚ)) d a b = ((gram B d a b : ℤ) : ℚ) := by
  simp only [gram, Int.cast_sum, Int.cast_mul]

/-- Every Gram prefix determinant commutes with the integer-to-rational embedding. -/
theorem leadMinor_gram_intCast (B : ℕ → ℕ → ℤ) (d k : ℕ) :
    leadMinor (gram (fun i j => (B i j : ℚ)) d) k =
      ((leadMinor (gram B d) k : ℤ) : ℚ) := by
  have hg : gram (fun i j => (B i j : ℚ)) d =
      fun a b => ((gram B d a b : ℤ) : ℚ) := by
    funext a b
    exact gram_intCast B d a b
  rw [hg]
  exact (leadMinor_intCast (gram B d) k).symm

/-- Rational embedding preserves exactly the dependent integer prefixes. -/
theorem dependentRowPrefixes_intCast_eq (B : ℕ → ℕ → ℤ) (d : ℕ) :
    dependentRowPrefixes (fun i j => (B i j : ℚ)) d = dependentRowPrefixes B d := by
  ext k
  simp only [mem_dependentRowPrefixes, leadMinor_gram_intCast, Int.cast_eq_zero]

/-- Rational embedding preserves the deterministic first free position. -/
theorem firstDependentRow_intCast_eq (B : ℕ → ℕ → ℤ) (d : ℕ) :
    firstDependentRow (fun i j => (B i j : ℚ)) d = firstDependentRow B d := by
  unfold firstDependentRow
  simp only [dependentRowPrefixes_intCast_eq]

/-- Bordered entry formulas commute with the integer-to-rational embedding. -/
theorem rowRelationBorder_intCast (B : ℕ → ℕ → ℤ) (d k i : ℕ) :
    rowRelationBorder (fun a b => (B a b : ℚ)) d k i =
      fun a b => ((rowRelationBorder B d k i a b : ℤ) : ℚ) := by
  funext a b
  unfold rowRelationBorder
  split_ifs <;> simp only [gram_intCast, Int.cast_zero, Int.cast_one]

/-- The integer bordered numerators are exact rational first-free numerators. -/
theorem rowRelationNumerator_intCast (B : ℕ → ℕ → ℤ) (d k i : ℕ) :
    rowRelationNumerator (fun a b => (B a b : ℚ)) d k i =
      ((rowRelationNumerator B d k i : ℤ) : ℚ) := by
  unfold rowRelationNumerator
  split_ifs
  · rw [rowRelationBorder_intCast]
    exact (leadMinor_intCast (rowRelationBorder B d k i) (k + 1)).symm
  · exact leadMinor_gram_intCast B d k
  · exact Int.cast_zero.symm

/-- The rational first-free coordinates are the exact integer numerators over the Gram minor. -/
theorem firstFreeVector_intCast_value (B : ℕ → ℕ → ℤ) (d : ℕ) (i : Fin d) :
    firstFreeVector (fun a b => (B a b : ℚ)) d i =
      ((rowRelationNumerator B d (firstDependentRow B d) i : ℤ) : ℚ) /
        ((leadMinor (gram B d) (firstDependentRow B d) : ℤ) : ℚ) := by
  simp only [firstFreeVector, firstDependentRow_intCast_eq,
    rowRelationNumerator_intCast, leadMinor_gram_intCast]

/-- Uniform rescaling multiplies a Gram entry by the square of the scale. -/
theorem gram_smul (B : ℕ → ℕ → ℚ) (d : ℕ) (c : ℚ) (a b : ℕ) :
    gram (fun i j => c * B i j) d a b = c ^ 2 * gram B d a b := by
  unfold gram
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A rescaled Gram prefix has the expected determinant scaling. -/
theorem leadMinor_gram_smul (B : ℕ → ℕ → ℚ) (d k : ℕ) (c : ℚ) :
    leadMinor (gram (fun i j => c * B i j) d) k =
      (c ^ 2) ^ k * leadMinor (gram B d) k := by
  have hm : (Matrix.of fun a b : Fin k => gram (fun i j => c * B i j) d a b) =
      c ^ 2 • (Matrix.of fun a b : Fin k => gram B d a b) := by
    ext a b
    exact gram_smul B d c a b
  change (Matrix.of fun a b : Fin k => gram (fun i j => c * B i j) d a b).det = _
  rw [hm, Matrix.det_smul, Fintype.card_fin]
  rfl

/-- Nonzero scalar multiplication preserves exactly the dependent prefixes. -/
theorem dependentRowPrefixes_smul_eq (B : ℕ → ℕ → ℚ) (d : ℕ) {c : ℚ} (hc : c ≠ 0) :
    dependentRowPrefixes (fun i j => c * B i j) d = dependentRowPrefixes B d := by
  ext k
  simp only [mem_dependentRowPrefixes, leadMinor_gram_smul, mul_eq_zero,
    pow_ne_zero _ (pow_ne_zero _ hc), false_or]

/-- Nonzero scalar multiplication preserves the deterministic first free position. -/
theorem firstDependentRow_smul_eq (B : ℕ → ℕ → ℚ) (d : ℕ) {c : ℚ} (hc : c ≠ 0) :
    firstDependentRow (fun i j => c * B i j) d = firstDependentRow B d := by
  unfold firstDependentRow
  simp only [dependentRowPrefixes_smul_eq B d hc]

/-- The distinguished first-free vector is invariant under nonzero uniform rescaling. -/
theorem firstFreeVector_smul_eq {B : ℕ → ℕ → ℚ} {d : ℕ} (hd : 0 < d)
    (hdet : (Matrix.of fun i j : Fin d => B i j).det = 0) {c : ℚ} (hc : c ≠ 0) :
    firstFreeVector (fun i j => c * B i j) d = firstFreeVector B d := by
  have hm : (Matrix.of fun i j : Fin d => c * B i j) =
      c • (Matrix.of fun i j : Fin d => B i j) := by ext i j; rfl
  have hdet' : (Matrix.of fun i j : Fin d => c * B i j).det = 0 := by
    rw [hm, Matrix.det_smul, hdet, mul_zero]
  have hkernel : firstFreeVector B d ᵥ* (Matrix.of fun i j : Fin d => c * B i j) = 0 := by
    rw [hm, Matrix.vecMul_smul, firstFreeVector_vecMul_eq_zero hd hdet, smul_zero]
  have hfree := firstDependentRow_lt_of_det_eq_zero hd hdet
  have hsame := firstDependentRow_smul_eq B d hc
  symm
  apply firstFreeVector_unique hd hdet' (firstFreeVector B d) hkernel
  · simpa only [hsame] using firstFreeVector_first hfree
  · intro i hi
    rw [hsame] at hi
    exact firstFreeVector_eq_zero_of_lt hi

/-- Active-square agreement preserves every contained Gram prefix determinant. -/
theorem leadMinor_gram_congr {R : Type*} [CommRing R] (B C : ℕ → ℕ → R) (d k : ℕ)
    (hk : k ≤ d) (hBC : ∀ i < d, ∀ j < d, B i j = C i j) :
    leadMinor (gram B d) k = leadMinor (gram C d) k := by
  change (Matrix.of fun a b : Fin k => gram B d a b).det =
    (Matrix.of fun a b : Fin k => gram C d a b).det
  congr 1
  ext a b
  simp only [Matrix.of_apply]
  unfold gram
  apply Finset.sum_congr rfl
  intro j _
  rw [hBC a (lt_of_lt_of_le a.isLt hk) j j.isLt,
    hBC b (lt_of_lt_of_le b.isLt hk) j j.isLt]

/-- The first dependent prefix uses only the active square of the entry family. -/
theorem firstDependentRow_congr {R : Type*} [CommRing R] [DecidableEq R]
    (B C : ℕ → ℕ → R) (d : ℕ) (hBC : ∀ i < d, ∀ j < d, B i j = C i j) :
    firstDependentRow B d = firstDependentRow C d := by
  have hs : dependentRowPrefixes B d = dependentRowPrefixes C d := by
    ext k
    constructor
    · intro hk
      have hm := mem_dependentRowPrefixes.mp hk
      apply mem_dependentRowPrefixes.mpr
      refine ⟨hm.1, ?_⟩
      rw [← leadMinor_gram_congr B C d (k + 1) (by omega) hBC]
      exact hm.2
    · intro hk
      have hm := mem_dependentRowPrefixes.mp hk
      apply mem_dependentRowPrefixes.mpr
      refine ⟨hm.1, ?_⟩
      rw [leadMinor_gram_congr B C d (k + 1) (by omega) hBC]
      exact hm.2
  unfold firstDependentRow
  rw [hs]

/-- The first-free vector also uses only the active square of a singular matrix. -/
theorem firstFreeVector_congr (B C : ℕ → ℕ → ℚ) (d : ℕ) (hd : 0 < d)
    (hBC : ∀ i < d, ∀ j < d, B i j = C i j)
    (hdet : (Matrix.of fun i j : Fin d => B i j).det = 0) :
    firstFreeVector B d = firstFreeVector C d := by
  have hm : (Matrix.of fun i j : Fin d => B i j) =
      (Matrix.of fun i j : Fin d => C i j) := by
    ext i j
    exact hBC i i.isLt j j.isLt
  have hdet' : (Matrix.of fun i j : Fin d => C i j).det = 0 := by rwa [← hm]
  have hkernel := firstFreeVector_vecMul_eq_zero hd hdet
  rw [hm] at hkernel
  have hsame := firstDependentRow_congr B C d hBC
  have hfree := firstDependentRow_lt_of_det_eq_zero hd hdet
  apply firstFreeVector_unique hd hdet' (firstFreeVector B d) hkernel
  · simpa only [← hsame] using firstFreeVector_first hfree
  · intro i hi
    rw [← hsame] at hi
    exact firstFreeVector_eq_zero_of_lt hi

/-- A nonsingular Gram prefix forces independence of the corresponding integer rows. -/
theorem rowsIndep_of_gram_leadMinor_ne_zero (B : ℕ → ℕ → ℤ) (d k : ℕ)
    (hG : leadMinor (gram B d) k ≠ 0) : RowsIndep B k d := by
  intro x hx
  let P := rowsQ B k d
  have hker : x ᵥ* P = 0 := by
    ext j
    exact hx j
  have heq : P * Pᵀ = Matrix.of fun a b : Fin k => gram (fun i j => (B i j : ℚ)) d a b := by
    ext a b
    rfl
  have hGq : (P * Pᵀ).det ≠ 0 := by
    rw [heq]
    change leadMinor (gram (fun i j => (B i j : ℚ)) d) k ≠ 0
    rw [leadMinor_gram_intCast]
    exact_mod_cast hG
  have hinj : Function.Injective (P * Pᵀ).vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr
      ((P * Pᵀ).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hGq))
  apply hinj
  change x ᵥ* (P * Pᵀ) = (0 : Fin k → ℚ) ᵥ* (P * Pᵀ)
  rw [← Matrix.vecMul_vecMul, hker, Matrix.zero_vecMul, Matrix.zero_vecMul]

/-- The Gram denominator before the first free position is strictly positive. -/
theorem firstFreeDen_pos (B : ℕ → ℕ → ℤ) (d : ℕ) :
    0 < leadMinor (gram B d) (firstDependentRow B d) := by
  exact gram_leadMinor_pos
    (rowsIndep_of_gram_leadMinor_ne_zero B d _ (firstDependentRow_prefix_ne_zero B d le_rfl))
    le_rfl

end LinearProgramming
