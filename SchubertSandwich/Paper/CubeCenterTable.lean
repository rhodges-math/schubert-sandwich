import SchubertSandwich.Paper.CubeCenterOutputs

/-! # Binary table of the affine center data -/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming CubeCovers

/-- The positive common denominator of the value, derivative and marker coefficients. -/
def cubeCenterDenominator (n p : ℕ) : ℤ := (2 : ℤ) ^ (cubeEvaluationPrecision n p + 2)

private def affineTable (d W : ℕ) (den marker : ℤ) (coeff : ℕ → ℕ → ℤ) : List Bool :=
  word W den ++ word W marker ++
    (List.range (d + 1)).flatMap fun component =>
      (List.range d).flatMap fun row => word W (coeff component row)

/-- The coefficient table contains the denominator, marker, value, and Jacobian columns. -/
def cubeCenterTable (z : List Bool) (p : ℕ) (index : CubeIndex (inputDimension z) p) : List Bool :=
  affineTable (coordinateDimension (inputDimension z)) (cubeCenterWorkingWidth z p)
    (cubeCenterDenominator (inputDimension z) p) (cubeCenterMarkerNumerator z p index)
    (cubeCenterCoordinateNumerator z p index)

private theorem affineTable_mem_FP {D W : List Bool → ℕ} {A M : List Bool → ℤ}
    {C : List Bool → ℕ → ℕ → ℤ} (hD : UnaryFn D)
    (hden : WordFn W A) (hm : WordFn W M)
    (hC : WordFn (fun y => W (pairFst (pairFst y))) fun y =>
      C (pairFst (pairFst y)) (pairSnd (pairFst y)).length (pairSnd y).length) :
    (fun y => affineTable (D y) (W y) (A y) (M y) (C y)) ∈ FP := by
  let column (y : List Bool) (component : ℕ) : List Bool :=
    (List.range (D y)).flatMap fun row => word (W y) (C y component row)
  have hcol : (fun y => column (pairFst y) (pairSnd y).length) ∈ FP :=
    flatMap_range_mem_FP' (e := fun y r => word (W (pairFst y))
      (C (pairFst y) (pairSnd y).length r)) (hD.comp pairFst_mem_FP) hC
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hden hm)
    (flatMap_range_mem_FP' (e := column) (hD.add (UnaryFn.const 1)) hcol)

/-- The coefficient table is computed from a triple, unary precision and fixed-width indices. -/
theorem cubeCenterTable_mem_FP {Z X : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hX : X ∈ FP) (hP : UnaryFn P) :
    (fun y => cubeCenterTable (Z y) (P y)
      (fixedFields (P y) (coordinateDimension (inputDimension (Z y))) (X y))) ∈ FP := by
  let J := fun y => fixedFields (P y) (coordinateDimension (inputDimension (Z y))) (X y)
  let d := fun y => coordinateDimension (inputDimension (Z y))
  let W := fun y => cubeCenterWorkingWidth (Z y) (P y)
  have hd : UnaryFn d := coordinateDimension_unary (inputDimension_unary hZ)
  have hW : UnaryFn W := cubeCenterWorkingWidth_unary hZ hP
  have ha : UnaryFn fun y => cubeEvaluationPrecision (inputDimension (Z y)) (P y) + 2 :=
    (cubeEvaluationPrecision_unary hZ hP).add (UnaryFn.const 2)
  have hden : WordFn W (fun y => cubeCenterDenominator (inputDimension (Z y)) (P y)) :=
    (WordFn.const hW 2).pow ha
  have hm := cubeCenterMarkerNumerator_wordFn hZ hX hP
  exact affineTable_mem_FP (C := fun y => cubeCenterCoordinateNumerator (Z y) (P y) (J y))
    hd hden hm (cubeCenterCoordinateNumerator_wordFn (mem_FP_comp ctx₂_mem_FP hZ)
      (mem_FP_comp ctx₂_mem_FP hX) (hP.comp ctx₂_mem_FP)
      (UnaryFn.idx.comp pairFst_mem_FP) UnaryFn.idx)

/-- The common arithmetic width for an arbitrary encoded signed dyadic center. -/
def dyadicCenterWorkingWidth (z : List Bool) (p exponent : ℕ) (point : List Bool) : ℕ :=
  dyadicMapWorkingWidth z (cubeEvaluationPrecision (inputDimension z) p)
    (dyadicPointBitBudget exponent point)

/-- The assembled value and Jacobian numerators at a signed dyadic center. -/
def dyadicCenterCoordinateNumerator (z : List Bool) (p exponent : ℕ) (point : List Bool)
    (component row : ℕ) : ℤ :=
  dyadicCoordinateNumerator z exponent (cubeEvaluationPrecision (inputDimension z) p)
    (dyadicPointBitBudget exponent point) point component row

/-- The assembled distance marker numerator at a signed dyadic center. -/
def dyadicCenterMarkerNumerator (z : List Bool) (p exponent : ℕ) (point : List Bool) : ℤ :=
  dyadicMarkerNumerator z exponent (cubeEvaluationPrecision (inputDimension z) p)
    (dyadicPointBitBudget exponent point) point 0

/-- The same coefficient-table format can encode any signed dyadic center. -/
def dyadicCenterTable (z : List Bool) (p exponent : ℕ) (point : List Bool) : List Bool :=
  affineTable (coordinateDimension (inputDimension z)) (dyadicCenterWorkingWidth z p exponent point)
    (cubeCenterDenominator (inputDimension z) p) (dyadicCenterMarkerNumerator z p exponent point)
    (dyadicCenterCoordinateNumerator z p exponent point)

/-- The width at a signed dyadic center is polynomial-time in the two unary precisions and point. -/
theorem dyadicCenterWorkingWidth_unary {Z X : List Bool → List Bool} {P E : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) (hE : UnaryFn E) (hX : X ∈ FP) :
    UnaryFn fun y => dyadicCenterWorkingWidth (Z y) (P y) (E y) (X y) :=
  dyadicMapWorkingWidth_unary hZ (cubeEvaluationPrecision_unary hZ hP)
    (dyadicPointBitBudget_unary hE hX)

/-- A signed dyadic center's assembled coefficients are available as polynomial-time words. -/
theorem dyadicCenterCoordinateNumerator_wordFn {Z X : List Bool → List Bool}
    {P E C R : List Bool → ℕ} (hZ : Z ∈ FP) (hP : UnaryFn P) (hE : UnaryFn E)
    (hX : X ∈ FP) (hC : UnaryFn C) (hR : UnaryFn R) :
    WordFn (fun y => dyadicCenterWorkingWidth (Z y) (P y) (E y) (X y)) fun y =>
      dyadicCenterCoordinateNumerator (Z y) (P y) (E y) (X y) (C y) (R y) :=
  dyadicCoordinateNumerator_wordFn hZ hX hE (cubeEvaluationPrecision_unary hZ hP)
    (dyadicPointBitBudget_unary hE hX) hC hR fun _ => le_max_left _ _

/-- A signed dyadic center's marker numerator is available as a polynomial-time word. -/
theorem dyadicCenterMarkerNumerator_wordFn {Z X : List Bool → List Bool}
    {P E : List Bool → ℕ} (hZ : Z ∈ FP) (hP : UnaryFn P) (hE : UnaryFn E) (hX : X ∈ FP) :
    WordFn (fun y => dyadicCenterWorkingWidth (Z y) (P y) (E y) (X y)) fun y =>
      dyadicCenterMarkerNumerator (Z y) (P y) (E y) (X y) :=
  dyadicMarkerNumerator_wordFn hZ hX hE (cubeEvaluationPrecision_unary hZ hP)
    (dyadicPointBitBudget_unary hE hX) (UnaryFn.const 0) fun _ => le_max_left _ _

/-- The whole rational affine table is polynomial-time for any encoded signed dyadic center. -/
theorem dyadicCenterTable_mem_FP {Z X : List Bool → List Bool} {P E : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) (hE : UnaryFn E) (hX : X ∈ FP) :
    (fun y => dyadicCenterTable (Z y) (P y) (E y) (X y)) ∈ FP := by
  let W y := dyadicCenterWorkingWidth (Z y) (P y) (E y) (X y)
  have hW : UnaryFn W := dyadicCenterWorkingWidth_unary hZ hP hE hX
  have ha := (cubeEvaluationPrecision_unary hZ hP).add (UnaryFn.const 2)
  have hden : WordFn W fun y => cubeCenterDenominator (inputDimension (Z y)) (P y) :=
    (WordFn.const hW 2).pow ha
  exact affineTable_mem_FP
    (C := fun y => dyadicCenterCoordinateNumerator (Z y) (P y) (E y) (X y))
    (coordinateDimension_unary (inputDimension_unary hZ)) hden
    (dyadicCenterMarkerNumerator_wordFn hZ hP hE hX)
    (dyadicCenterCoordinateNumerator_wordFn (mem_FP_comp ctx₂_mem_FP hZ)
      (hP.comp ctx₂_mem_FP) (hE.comp ctx₂_mem_FP) (mem_FP_comp ctx₂_mem_FP hX)
      (UnaryFn.idx.comp pairFst_mem_FP) UnaryFn.idx)

/-- The rational coefficient record denoted by the serialized table. -/
def cubeCenterTableValue (n W : ℕ) (bits : List Bool) :
    RationalAffineData (coordinateDimension n) :=
  let d := coordinateDimension n
  let cols := bits.drop (2 * W)
  let column (j : ℕ) := blockOf (d * W) cols j
  let coeff (j i : ℕ) := wordInt (blockOf W (column j) i)
  RationalAffineData.ofIntegerData (wordInt (blockOf W bits 0))
    (fun i j => coeff (j.val + 1) i.val) (fun i => coeff 0 i.val) (wordInt (blockOf W bits 1))

private theorem two_headerWords {W : ℕ} (D M cols : List Bool)
    (hD : D.length = W) (hM : M.length = W) :
    blockOf W (D ++ M ++ cols) 0 = D ∧ blockOf W (D ++ M ++ cols) 1 = M := by
  let headerWord (i : ℕ) := if i = 0 then D else M
  have hp : (List.range 2).flatMap headerWord = D ++ M := by
    simp [List.range_succ, headerWord]
  have hl (i : ℕ) : (headerWord i).length = W := by
    unfold headerWord
    split_ifs <;> assumption
  have hhead (j : ℕ) (hj : j < 2) : blockOf W (D ++ M ++ cols) j = headerWord j := by
    rw [blockOf_append_of_le W (D ++ M) cols j (by
      rw [List.length_append, hD, hM, ← two_mul]
      exact Nat.mul_le_mul_right W (by omega)), ← hp]
    exact blockOf_flatMap hl 2 j hj
  exact ⟨hhead 0 (by decide), hhead 1 (by decide)⟩

private theorem tableValue_of_coefficients (n W : ℕ) (den marker : ℤ)
    (e : ℕ → ℕ → ℤ) (hden : Fits W den) (hmarker : Fits W marker)
    (hcoeff : ∀ j i, Fits W (e j i)) :
    let d := coordinateDimension n
    let D := word W den
    let M := word W marker
    let cols := (List.range (d + 1)).flatMap fun j =>
      (List.range d).flatMap fun i => word W (e j i)
    cubeCenterTableValue n W (D ++ M ++ cols) =
      RationalAffineData.ofIntegerData den (fun i j => e (j.val + 1) i.val)
        (fun i => e 0 i.val) marker := by
  let d := coordinateDimension n
  let column (j : ℕ) := (List.range d).flatMap fun i => word W (e j i)
  let D := word W den
  let M := word W marker
  let cols := (List.range (d + 1)).flatMap column
  have hD : D.length = W := length_word _ _
  have hM : M.length = W := length_word _ _
  have hc (j : ℕ) : (column j).length = d * W :=
    length_flatMap_range_const d W _ (fun _ => length_word _ _)
  have hd : (D ++ M ++ cols).drop (2 * W) = cols := by
    apply List.drop_left'
    rw [List.length_append, hD, hM, two_mul]
  obtain ⟨h0, h1⟩ := two_headerWords D M cols hD hM
  have he (j i : ℕ) (hj : j < d + 1) (hi : i < d) :
      wordInt (blockOf W (blockOf (d * W) cols j) i) = e j i := by
    rw [blockOf_flatMap hc _ _ hj, blockOf_flatMap (fun _ => length_word _ _) _ _ hi,
      wordInt_word (hcoeff j i)]
  change RationalAffineData.ofIntegerData (wordInt (blockOf W (D ++ M ++ cols) 0))
    (fun i j => wordInt (blockOf W (blockOf (d * W) ((D ++ M ++ cols).drop (2 * W))
      (j.val + 1)) i.val))
      (fun i => wordInt (blockOf W (blockOf (d * W) ((D ++ M ++ cols).drop (2 * W)) 0) i.val))
    (wordInt (blockOf W (D ++ M ++ cols) 1)) = _
  rw [hd, h0, h1, wordInt_word hden, wordInt_word hmarker]
  congr 1
  · funext i j
    exact he _ _ (by have := j.isLt; omega) i.isLt
  · funext i
    exact he _ _ (Nat.succ_pos _) i.isLt

/-- Interpret the common-denominator affine data for any signed dyadic center. -/
def dyadicCenterData (z : List Bool) (p exponent : ℕ) (point : List Bool) :
    RationalAffineData (coordinateDimension (inputDimension z)) :=
  RationalAffineData.ofIntegerData (cubeCenterDenominator (inputDimension z) p)
    (fun i j => dyadicCenterCoordinateNumerator z p exponent point (j.val + 1) i.val)
    (fun i => dyadicCenterCoordinateNumerator z p exponent point 0 i.val)
    (dyadicCenterMarkerNumerator z p exponent point)

/-- The assembled value or Jacobian coefficient fits the chosen arithmetic width. -/
theorem dyadicCenterCoordinateNumerator_fits (z : List Bool) (p exponent : ℕ)
    (point : List Bool) (component row : ℕ) :
    Fits (dyadicCenterWorkingWidth z p exponent point)
      (dyadicCenterCoordinateNumerator z p exponent point component row) :=
  dyadicCoordinateNumerator_fits z exponent _ _ point component row (le_max_left _ _)

/-- The assembled distance marker fits the chosen arithmetic width. -/
theorem dyadicCenterMarkerNumerator_fits (z : List Bool) (p exponent : ℕ) (point : List Bool) :
    Fits (dyadicCenterWorkingWidth z p exponent point)
      (dyadicCenterMarkerNumerator z p exponent point) :=
  dyadicMarkerNumerator_fits z exponent _ _ point 0 (le_max_left _ _)

/-- Decoding the table recovers the rational data used by the affine tests. -/
theorem dyadicCenterTableValue_eq (z : List Bool) (p exponent : ℕ) (point : List Bool) :
    cubeCenterTableValue (inputDimension z) (dyadicCenterWorkingWidth z p exponent point)
      (dyadicCenterTable z p exponent point) = dyadicCenterData z p exponent point :=
  tableValue_of_coefficients (inputDimension z) (dyadicCenterWorkingWidth z p exponent point)
    (cubeCenterDenominator (inputDimension z) p) (dyadicCenterMarkerNumerator z p exponent point)
    (dyadicCenterCoordinateNumerator z p exponent point) (dyadicMapDenominator_fits z _ _)
    (dyadicCenterMarkerNumerator_fits z p exponent point)
    (dyadicCenterCoordinateNumerator_fits z p exponent point)

end Sandwich
