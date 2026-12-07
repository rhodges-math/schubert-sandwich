import SchubertSandwich.Paper.CubeCenterOutputs
import SchubertSandwich.Paper.CompressionSlabTable
import SchubertSandwich.Paper.RationalTargetScalars

/-! # Polynomial-time tables of dyadic discrepancy inequalities -/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming CubeCovers

/-- The center Jacobian at the common coefficient denominator. -/
def dyadicSlabMatrix (z : List Bool) (p : ℕ) (Q : CubeIndex (inputDimension z) p)
    (i j : ℕ) : ℤ := cubeCenterCoordinateNumerator z p Q (j + 1) i

/-- The input magnitude budget includes the matrix and all cleared scalar quantities. -/
def dyadicSlabBudget (z : List Bool) (p : ℕ) : ℕ :=
  let n := inputDimension z
  cubeCenterWorkingWidth z p + 2 * centerScaleExponent n p + 4 * coordinateDimension n + 32

/-- The output word width bounds all polynomial-time inverse and normal computations. -/
def dyadicSlabWidth (z : List Bool) (p : ℕ) : ℕ :=
  compressionSlabWidth (coordinateDimension (inputDimension z)) (dyadicSlabBudget z p) +
    dyadicSlabBudget z p + 2

/-- The case is failing, passing with small inverse, or passing with large inverse. -/
def dyadicSlabCase (z : List Bool) (p : ℕ) (Q : CubeIndex (inputDimension z) p) : ℕ :=
  let n := inputDimension z
  compressionSlabCase (dyadicSlabMatrix z p Q) (coordinateDimension n) (centerScale n p)
    (centerRadiusNum n p) (centerGoodNum n p)

/-- The case determines the length of the ordered list. -/
def dyadicSlabCount (z : List Bool) (p : ℕ) (Q : CubeIndex (inputDimension z) p) : ℕ :=
  compressionSlabCount (coordinateDimension (inputDimension z)) (dyadicSlabCase z p Q)

/-- Select a signed row by slot, or use the sole row of the other cases. -/
def dyadicSlabRowNumber (z : List Bool) (p : ℕ) (Q : CubeIndex (inputDimension z) p)
    (k : ℕ) : ℕ :=
  let n := inputDimension z
  let d := coordinateDimension n
  let tag := dyadicSlabCase z p Q
  compressionSlabRowNumber (dyadicSlabMatrix z p Q) d (centerScale n p) tag k

/-- A negative row is an odd slot of the small-inverse list. -/
def dyadicSlabNegative (z : List Bool) (p : ℕ) (Q : CubeIndex (inputDimension z) p)
    (k : ℕ) : Bool := compressionSlabNegative (dyadicSlabCase z p Q) k

/-- The cleared inequality selected at one slot of the dyadic list. -/
def dyadicClearedSlab (z : List Bool) (p : ℕ) (Q : CubeIndex (inputDimension z) p)
    (hn : 0 < inputDimension z) (k : ℕ) :
    DiscrepancySlab ℤ (coordinateDimension (inputDimension z)) :=
  let n := inputDimension z
  compressionSlabData (dyadicSlabMatrix z p Q) (coordinateDimension n) (coordinateDimension_pos hn)
    (centerScale n p) (centerRadiusNum n p) (centerErrorNum n p) (coverBound n)
    (dyadicSlabCase z p Q) (dyadicSlabRowNumber z p Q k) (dyadicSlabNegative z p Q k)

/-- The encoded list has one lower endpoint, one upper endpoint and the homogeneous row per slot. -/
def dyadicSlabTable (z : List Bool) (p : ℕ) (Q : CubeIndex (inputDimension z) p) : List Bool :=
  let n := inputDimension z
  let d := coordinateDimension n
  let W := dyadicSlabWidth z p
  let B := dyadicSlabMatrix z p Q
  let D := centerScale n p
  let R := centerRadiusNum n p
  let E := centerErrorNum n p
  let tag := dyadicSlabCase z p Q
  compressionSlabTable B d W tag D R E

private theorem dyadicSlabBudget_unary {Z : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) : UnaryFn fun y => dyadicSlabBudget (Z y) (P y) := by
  have hn := inputDimension_unary hZ
  exact (((cubeCenterWorkingWidth_unary hZ hP).add
    ((UnaryFn.const 2).mul (centerScaleExponent_unary hn hP))).add
    ((UnaryFn.const 4).mul (coordinateDimension_unary hn))).add (UnaryFn.const 32)

private theorem dyadicSlabWidth_unary {Z : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) : UnaryFn fun y => dyadicSlabWidth (Z y) (P y) := by
  have hA := dyadicSlabBudget_unary hZ hP
  exact ((compressionSlabWidth_unary (coordinateDimension_unary (inputDimension_unary hZ)) hA).add
    hA).add (UnaryFn.const 2)

private theorem dyadicSlabWidth_ge_center (z : List Bool) (p : ℕ) :
    cubeCenterWorkingWidth z p ≤ dyadicSlabWidth z p := by
  dsimp only [dyadicSlabWidth, dyadicSlabBudget]
  omega

private theorem dyadicSlabMatrix_abs_le (z : List Bool) (p : ℕ) (Q : CubeIndex (inputDimension z) p)
    (i j : ℕ) : |dyadicSlabMatrix z p Q i j| ≤ (2 : ℤ) ^ dyadicSlabBudget z p := by
  have h := cubeCenterCoordinateNumerator_fits z p Q (j + 1) i
  unfold Fits at h
  exact h.le.trans (pow_le_pow_right₀ (by norm_num) (by dsimp only [dyadicSlabBudget]; omega))

private theorem shifted_center_pow_abs_le (n p b : ℕ) :
    |(2 : ℤ) ^ (centerScaleExponent n p - b)| ≤ (2 : ℤ) ^ centerScaleExponent n p := by
  rw [abs_of_nonneg (by positivity)]
  exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le ..)

private theorem dyadicSlabScalar_bounds (z : List Bool) (p : ℕ) :
    let n := inputDimension z
    let A := dyadicSlabBudget z p
    |centerScale n p| ≤ (2 : ℤ) ^ A ∧ |centerRadiusNum n p| ≤ (2 : ℤ) ^ A ∧
      |centerErrorNum n p| ≤ (2 : ℤ) ^ A ∧ |centerGoodNum n p| ≤ (2 : ℤ) ^ A := by
  let n := inputDimension z
  let a := centerScaleExponent n p
  let b := 28 + 4 * coordinateDimension n
  let A := dyadicSlabBudget z p
  have hk : |(coverBound n : ℤ)| ≤ (2 : ℤ) ^ b := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (Nat.le_succ _).trans (coverBound_succ_le_two_pow n)
  have hab : a + (b + a) + 1 ≤ A := by dsimp [A, b, a, n, dyadicSlabBudget]; omega
  have hscale : |centerScale n p| ≤ (2 : ℤ) ^ a := by
    unfold centerScale
    rw [abs_of_nonneg (by positivity)]
  have hR := shifted_center_pow_abs_le n p (p + 1)
  have hE := abs_mul_le_two_pow hk (shifted_center_pow_abs_le n p (2 * p + 2))
  have hG := abs_add_le_two_pow (shifted_center_pow_abs_le n p (3 * p))
    (abs_mul_le_two_pow hk (shifted_center_pow_abs_le n p p))
  exact ⟨hscale.trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    hR.trans (pow_le_pow_right₀ (by norm_num) (by omega)),
    hE.trans (pow_le_pow_right₀ (by norm_num) (by omega)), hG.trans
      (pow_le_pow_right₀ (by norm_num) hab)⟩

/-- Every entry is representable by the signed words in the compiled list. -/
theorem dyadicClearedSlab_fits (z : List Bool) (p : ℕ) (Q : CubeIndex (inputDimension z) p)
    (hn : 0 < inputDimension z) (k : ℕ) :
    let W := dyadicSlabWidth z p
    let S := dyadicClearedSlab z p Q hn k
    Fits W S.lower ∧ Fits W S.upper ∧ ∀ i, Fits W (S.row i) := by
  let d := coordinateDimension (inputDimension z)
  let a := dyadicSlabBudget z p
  let W := dyadicSlabWidth z p
  let B := dyadicSlabMatrix z p Q
  let tag := dyadicSlabCase z p Q
  have hW : compressionSlabWidth d a ≤ W := by dsimp only [W, d, a, dyadicSlabWidth]; omega
  have hB i (_ : i < d) j (_ : j < d) := dyadicSlabMatrix_abs_le z p Q i j
  obtain ⟨hD, hR, hE, _⟩ := dyadicSlabScalar_bounds z p
  exact ⟨compressionSlab_fits (compressionSlabLower_abs_le hB hD hR hE tag) hW,
    compressionSlab_fits (compressionSlabUpper_abs_le hB hD hR hE tag) hW,
    fun i => compressionSlab_fits (compressionSlabRow_abs_le hB hD tag _ _ i) hW⟩

/-- All fields of the list can be computed in polynomial time from the parsed triple and indices. -/
theorem dyadicSlabTable_mem_FP {Z X : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hP : UnaryFn P) :
    (fun y => dyadicSlabTable (Z y) (P y)
      (fixedFields (P y) (coordinateDimension (inputDimension (Z y))) (X y))) ∈ FP := by
  let Q := fun y => fixedFields (P y) (coordinateDimension (inputDimension (Z y))) (X y)
  let N := fun y => inputDimension (Z y)
  let Dim := fun y => coordinateDimension (N y)
  let B := fun y => dyadicSlabMatrix (Z y) (P y) (Q y)
  let A := fun y => dyadicSlabBudget (Z y) (P y)
  let W := fun y => dyadicSlabWidth (Z y) (P y)
  let D := fun y => centerScale (N y) (P y)
  let R := fun y => centerRadiusNum (N y) (P y)
  let E := fun y => centerErrorNum (N y) (P y)
  let G := fun y => centerGoodNum (N y) (P y)
  let Tag := fun y => dyadicSlabCase (Z y) (P y) (Q y)
  let matrix := fun y => matStr (W y) (B y) (Dim y) (Dim y)
  have hN : UnaryFn N := inputDimension_unary hZ
  have hd : UnaryFn Dim := coordinateDimension_unary hN
  have hW : UnaryFn W := dyadicSlabWidth_unary hZ hP
  have hD : WordFn W D := centerScale_wordFn hN hP hW
  have hR : WordFn W R := centerRadiusNum_wordFn hN hP hW
  have hE : WordFn W E := centerErrorNum_wordFn hN hP hW
  have hG : WordFn W G := centerGoodNum_wordFn hN hP hW
  have hWidth y : compressionSlabWidth (Dim y) (A y) ≤ W y := by
    dsimp only [W, dyadicSlabWidth, Dim, N, A]
    omega
  have bD y : |D y| ≤ (2 : ℤ) ^ A y := (dyadicSlabScalar_bounds (Z y) (P y)).1
  have bR y : |R y| ≤ (2 : ℤ) ^ A y := (dyadicSlabScalar_bounds (Z y) (P y)).2.1
  have bG y : |G y| ≤ (2 : ℤ) ^ A y := (dyadicSlabScalar_bounds (Z y) (P y)).2.2.2
  have bB y i (_ : i < Dim y) j (_ : j < Dim y) := dyadicSlabMatrix_abs_le (Z y) (P y) (Q y) i j
  have hmatrix : matrix ∈ FP := by
    apply matStr_mem_FP hd hd
    exact cubeCenterCoordinate_wordFn_of_width (mem_FP_comp pairFst_mem_FP hZ)
      (mem_FP_comp pairFst_mem_FP hX) (hP.comp pairFst_mem_FP)
      ((UnaryFn.idx.mod (hd.comp pairFst_mem_FP)).add (UnaryFn.const 1))
      (UnaryFn.idx.div (hd.comp pairFst_mem_FP)) (hW.comp pairFst_mem_FP)
      (fun y => dyadicSlabWidth_ge_center (Z (pairFst y)) (P (pairFst y)))
  have htag : UnaryFn Tag := compressionSlabCase_unary hW hd hD hR hG bD bR bG hmatrix
    (fun _ => rfl) bB hWidth
  exact compressionSlabTable_mem_FP hW hd htag hD hR hE bD hmatrix (fun _ => rfl) bB hWidth

end Sandwich
