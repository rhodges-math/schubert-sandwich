import SchubertSandwich.Paper.ShnpCheckSemantics

/-! # The certificate check accepts exactly the passing grid points

On an input with rank `inputDimension z`, length `L`, word `List.ofFn a`, triple code `z` and
grid fields `bits` (for instance `Sandwich.shnpTuple z L a bits`), the integer check
`Sandwich.ShnpAccepts` accepts exactly when `z` is a balanced triple of rank at least two and the
grid point read from `bits` passes the certificate test `Sandwich.ShnpPasses` for the target
`t(a)` of (6.23) at the tolerance exponent `T = b(n) · 4d(L + 2)` (`Sandwich.shnpAccepts_iff`).
-/

noncomputable section

namespace Sandwich

open Complexity ConditionalCounting Encodings LinearProgramming RelativizedClasses

/-- The grid point read from the fields of `bits`. -/
def shnpGridPoint (b : Polynomial ℕ) (z : List Bool) (L : ℕ) (bits : List Bool) :
    Fin (coordinateDimension (inputDimension z)) → ℕ :=
  fun i => fixedFieldValue
    (shnpGridExponent (coordinateDimension (inputDimension z)) (shnpTol b z L) + 1) bits i

/-- Serializing the fields of a natural-indexed function does not see the length's spelling. -/
theorem ofFn_congr_length {m m' : ℕ} (h : m = m') (f : ℕ → ℤ) :
    List.ofFn (fun i : Fin m => f i) = List.ofFn (fun i : Fin m' => f i) := by
  subst h
  rfl

/-- The parameters of the check on an input with the given fields. -/
theorem shnpTuple_params (b : Polynomial ℕ) {x z : List Bool} {L : ℕ} {a : Fin L → Bool}
    {bits : List Bool} (hr : shnpRank x = inputDimension z) (hl : shnpLength x = L)
    (hw : shnpWord x = List.ofFn a) (ht : shnpTriple x = z) (hb : shnpBits x = bits) :
    let d := coordinateDimension (inputDimension z)
    let q := shnpGridExponent d (shnpTol b z L)
    shnpDim x = d ∧ shnpRadiusExp b x = shnpTol b z L ∧ shnpGrid b x = q ∧
      (∀ i, shnpField b x i = fixedFieldValue (q + 1) bits i) ∧
      shnpNum b x = dyadicCenterCoordinateNumerator z q q (shnpPoint (shnpGridPoint b z L bits)) ∧
      shnpDen b x = cubeCenterDenominator (inputDimension z) q ∧
      shnpTargetExp b x = b.eval (inputDimension z) * (d * L) ∧
      shnpTarget b x = shnpTargetNum (b.eval (inputDimension z)) d L (List.ofFn a) := by
  have hD : shnpDim (x) = coordinateDimension (inputDimension z) := by
    unfold shnpDim
    rw [hr]
  have hT : shnpRadiusExp b (x) = shnpTol b z L := by
    unfold shnpRadiusExp shnpTol
    rw [hr, hl, hD]
  have hq : shnpGrid b (x) =
      shnpGridExponent (coordinateDimension (inputDimension z)) (shnpTol b z L) := by
    unfold shnpGrid
    rw [hD, hT]
  have hF : ∀ i, shnpField b (x) i = fixedFieldValue
      (shnpGridExponent (coordinateDimension (inputDimension z)) (shnpTol b z L) + 1) bits i := by
    intro i
    unfold shnpField
    rw [hq, hb]
  have hP : shnpPointCode b (x) = shnpPoint (shnpGridPoint b z L bits) := by
    unfold shnpPointCode shnpPoint shnpGridPoint
    simp only [hF]
    rw [ofFn_congr_length hD (fun i => (fixedFieldValue
      (shnpGridExponent (coordinateDimension (inputDimension z)) (shnpTol b z L) + 1)
        bits i : ℤ))]
  refine ⟨hD, hT, hq, hF, ?_, ?_, ?_, ?_⟩
  · funext c r
    unfold shnpNum
    rw [ht, hq, hP]
  · unfold shnpDen
    rw [ht, hq]
  · unfold shnpTargetExp
    rw [hr, hl, hD]
  · funext i
    unfold shnpTarget
    rw [hr, hl, hw, hD]

/-- The Jacobian matrix of the certificate data, written with integer numerators. -/
theorem shnpMatrix_shnpData (z : List Bool) (T : ℕ)
    (k : Fin (coordinateDimension (inputDimension z)) → ℕ) :
    shnpMatrix (shnpData z T k) =
      Matrix.of fun r j : Fin (coordinateDimension (inputDimension z)) =>
      ((dyadicCenterCoordinateNumerator z (shnpGridExponent (coordinateDimension
        (inputDimension z)) T) (shnpGridExponent (coordinateDimension (inputDimension z)) T)
          (shnpPoint k) (j + 1) r : ℤ) : ℝ) /
        (cubeCenterDenominator (inputDimension z)
          (shnpGridExponent (coordinateDimension (inputDimension z)) T) : ℝ) := by
  ext r j
  rw [shnpMatrix, Matrix.map_apply, Matrix.of_apply]
  simp [shnpData, dyadicCenterData, CubeCovers.RationalAffineData.ofIntegerData]

/-- The value of the certificate data, written with integer numerators. -/
theorem shnpData_value (z : List Bool) (T : ℕ)
    (k : Fin (coordinateDimension (inputDimension z)) → ℕ)
    (i : Fin (coordinateDimension (inputDimension z))) :
    (((shnpData z T k).value i : ℚ) : ℝ) =
      ((dyadicCenterCoordinateNumerator z (shnpGridExponent (coordinateDimension
        (inputDimension z)) T) (shnpGridExponent (coordinateDimension (inputDimension z)) T)
          (shnpPoint k) 0 i : ℤ) : ℝ) /
        (cubeCenterDenominator (inputDimension z)
          (shnpGridExponent (coordinateDimension (inputDimension z)) T) : ℝ) := by
  simp [shnpData, dyadicCenterData, CubeCovers.RationalAffineData.ofIntegerData]

/-- The radial coordinates are among the source coordinates. -/
theorem radial_lt_coordinateDimension (n : ℕ) : n * (n - 1) ≤ coordinateDimension n := by
  have h : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  unfold coordinateDimension
  omega

/-- **The check on an input with the given fields.** -/
theorem shnpAccepts_iff (b : Polynomial ℕ) {x z : List Bool} {L : ℕ} {a : Fin L → Bool}
    {bits : List Bool} (hr : shnpRank x = inputDimension z) (hl : shnpLength x = L)
    (hw : shnpWord x = List.ofFn a) (ht : shnpTriple x = z) (hb : shnpBits x = bits) :
    ShnpAccepts b x ↔
      ValidPermutationTriple z ∧ inputIsBalanced z ∧ 2 ≤ inputDimension z ∧
        ShnpPasses z (shnpTol b z L) (targetFromBits (b.eval (inputDimension z)) a)
          (shnpGridPoint b z L bits) := by
  obtain ⟨hD, hT, hq, hF, hN, hDen, hE, hTg⟩ := shnpTuple_params b hr hl hw ht hb
  have hpos : (0 : ℤ) < cubeCenterDenominator (inputDimension z)
      (shnpGridExponent (coordinateDimension (inputDimension z)) (shnpTol b z L)) := by
    unfold cubeCenterDenominator
    positivity
  unfold ShnpAccepts
  rw [bareissPositive_shnpGramMatrix_iff]
  simp only [shnpValueDiff, shnpValueBound, shnpGramMatrix, ht, hr, hl, hw, List.length_ofFn,
    hD, hT, hq, hF, hN, hDen, hE, hTg, true_and]
  simp only [ShnpPasses]
  have hsing := exists_small_image_iff_not_gramPositive
    (d := coordinateDimension (inputDimension z)) (s := shnpTol b z L + 1) hpos.ne'
    (fun r j => dyadicCenterCoordinateNumerator z
      (shnpGridExponent (coordinateDimension (inputDimension z)) (shnpTol b z L))
      (shnpGridExponent (coordinateDimension (inputDimension z)) (shnpTol b z L))
      (shnpPoint (shnpGridPoint b z L bits)) (j + 1) r)
  rw [shnpMatrix_shnpData, hsing]
  simp only [shnpData_value, shnpTargetNum_ofFn, shnp_value_iff hpos]
  have hrad := radial_lt_coordinateDimension (inputDimension z)
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, fun i => h4 i i.2, fun i => h5 i i.2, ?_⟩
    rcases h6 with ⟨i, hi, h⟩ | h
    · exact Or.inl ⟨⟨i, by omega⟩, hi, h⟩
    · exact Or.inr h
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨h1, h2, h3, fun i hi => h4 ⟨i, hi⟩, fun i hi => h5 ⟨i, hi⟩, ?_⟩
    rcases h6 with ⟨i, hi, h⟩ | h
    · exact Or.inl ⟨i, hi, h⟩
    · exact Or.inr h

/-- **The check on a well-formed input.** -/
theorem shnpAccepts_shnpTuple_iff (b : Polynomial ℕ) (z : List Bool) (L : ℕ)
    (a : Fin L → Bool) (bits : List Bool) :
    ShnpAccepts b (shnpTuple z L a bits) ↔
      ValidPermutationTriple z ∧ inputIsBalanced z ∧ 2 ≤ inputDimension z ∧
        ShnpPasses z (shnpTol b z L) (targetFromBits (b.eval (inputDimension z)) a)
          (shnpGridPoint b z L bits) := by
  obtain ⟨hr, hl, hw, ht, hb⟩ := shnpTuple_fields z L a bits
  exact shnpAccepts_iff b hr hl hw ht hb

end Sandwich
