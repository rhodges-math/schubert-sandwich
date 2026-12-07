import SchubertSandwich.Paper.DiscrepancyIntervals
import SchubertSandwich.Paper.DyadicPointwise
import SchubertSandwich.Paper.DyadicSlabTable
import SchubertSandwich.Paper.CompressionSlabListAgreement

/-! # Agreement of the computed list with the geometric inequalities -/

noncomputable section

namespace Sandwich

open CubeCovers CubeCovers.DiscrepancySlab Complexity Encodings LinearProgramming Matrix Set
open scoped BigOperators Classical

attribute [local irreducible] inputDimension cubeCenterCoefficientData cubeCenterCoordinateNumerator

private theorem dyadicSlabMatrix_ratio (z : List Bool) (p : ℕ) (Q : CubeIndex (inputDimension z) p)
    (i j : Fin (coordinateDimension (inputDimension z))) :
    (cubeCenterCoefficientData z p Q).linear i j =
      (dyadicSlabMatrix z p Q i j : ℚ) / (centerScale (inputDimension z) p : ℚ) := by
  rw [cubeCenterData_integer_rescale z p Q 1 (by decide)]
  simp only [RationalAffineData.ofIntegerData, one_mul, dyadicSlabMatrix, centerScale,
    centerScaleExponent]

private theorem center_mesh_fraction (n p : ℕ) :
    dyadicCubeSide p = 2 * (centerRadiusNum n p : ℚ) / (centerScale n p : ℚ) := by
  rw [mul_div_assoc, centerRadiusNum_fraction]
  change dyadicCubeSide p = 2 * (dyadicCubeSide p / 2)
  ring

private theorem center_good_fraction (n p : ℕ) :
    dyadicCubeEvalError p + (coverBound n : ℚ) * dyadicCubeSide p =
      (centerGoodNum n p : ℚ) / (centerScale n p : ℚ) := by
  simpa only [dyadicCubeEvalError_eq_cube] using (centerGoodNum_fraction n p).symm

private theorem center_case_eq (z : List Bool) (p : ℕ)
    (Q : CubeIndex (inputDimension z) p) (hn : 0 < inputDimension z) :
    let n := inputDimension z
    let data := cubeCenterCoefficientData z p Q
    let h := dyadicCubeSide p
    dyadicSlabCase z p Q = if data.RationalGood (dyadicCubeEvalError p) (coverBound n) h then
      if data.inverseNorm ^ 2 * h ≤ 1 then 1 else 2 else 0 :=
  compressionSlabCase_eq_rational (coordinateDimension_pos hn) (cubeCenterCoefficientData z p Q)
    (dyadicSlabMatrix z p Q) _ _ _ (centerScale_pos _ _) (by unfold centerGoodNum; positivity)
    (dyadicSlabMatrix_ratio z p Q) _ _ _ (center_mesh_fraction _ _) (center_good_fraction _ _)

/-- The table lists precisely the prescribed inequalities up to positive row scaling. -/
def DyadicSlabTableRepresents (z : List Bool) (p : ℕ) (Q : CubeIndex (inputDimension z) p)
    (hn : 0 < inputDimension z) : Prop :=
    let n := inputDimension z
    let d := coordinateDimension n
    let D := centerScale n p
    let L := dyadicDiscrepancySlabs p hn (cubeCenterCoefficientData z p Q)
    let W := dyadicSlabWidth z p
    L.length = dyadicSlabCount z p Q ∧
    dyadicSlabTable z p Q = (List.range L.length).flatMap (fun k =>
      let J := dyadicClearedSlab z p Q hn k
      word W J.lower ++ word W J.upper ++ vecStr W
        (compressionSlabRow (dyadicSlabMatrix z p Q) d D (dyadicSlabCase z p Q)
          (dyadicSlabRowNumber z p Q k) (dyadicSlabNegative z p Q k)) d) ∧
    ∀ k < L.length, ∃ S c, L[k]? = some S ∧ (0 : ℚ) < c ∧
      let J := dyadicClearedSlab z p Q hn k
      (∀ i, (J.row i : ℚ) = c * S.row i) ∧
      (J.lower : ℚ) = c * D * S.lower ∧ (J.upper : ℚ) = c * D * S.upper ∧
      J.pivot = S.pivot ∧ Fits W J.lower ∧ Fits W J.upper ∧ ∀ i, Fits W (J.row i)

/-- The computed list has the exact prescribed order and inequalities. -/
theorem dyadicSlabTable_encodes (z : List Bool) (p : ℕ) (Q : CubeIndex (inputDimension z) p)
    (hn : 0 < inputDimension z) : DyadicSlabTableRepresents z p Q hn := by
  unfold DyadicSlabTableRepresents
  let n := inputDimension z
  let d := coordinateDimension n
  let hd := coordinateDimension_pos hn
  let B := dyadicSlabMatrix z p Q
  let data := cubeCenterCoefficientData z p Q
  let h := dyadicCubeSide p
  let K : ℚ := coverBound n
  let δ := dyadicCubeEvalError p
  let normal := slabNormal data.linear
  let L := dyadicDiscrepancySlabs p hn data
  have htag := center_case_eq z p Q hn
  have hlen : L.length = dyadicSlabCount z p Q :=
    compressionSlabList_length hd data h K δ normal (dyadicSlabCase z p Q) htag
  refine ⟨hlen, ?_, ?_⟩
  · change dyadicSlabTable z p Q = (List.range L.length).flatMap _
    rw [hlen]
    rfl
  · intro k hk
    have hk' : k < dyadicSlabCount z p Q := hlen ▸ hk
    have he : (((coverBound n : ℤ) : ℚ) * h ^ 2 / 4) =
        (centerErrorNum n p : ℚ) / (centerScale n p : ℚ) := by
      rw [Int.cast_natCast]
      exact (centerErrorNum_fraction n p).symm
    have hG : 0 ≤ centerGoodNum n p := by unfold centerGoodNum; positivity
    have hg : δ + ((coverBound n : ℤ) : ℚ) * h =
        (centerGoodNum n p : ℚ) / (centerScale n p : ℚ) := by
      rw [Int.cast_natCast]
      exact center_good_fraction n p
    obtain ⟨S, c, hmem, hc, hr, hl, hu, hp⟩ := compressionSlabList_at_agrees hd data B
      (centerScale n p) (centerRadiusNum n p)
      (centerErrorNum n p) (coverBound n) (centerGoodNum n p) (centerScale_pos n p)
      hG (dyadicSlabMatrix_ratio z p Q) h δ (center_mesh_fraction n p) he hg k hk'
    exact ⟨S, c, hmem, hc, hr, hl, hu, hp, dyadicClearedSlab_fits z p Q hn k⟩

private theorem cubeCenterRowNorm_le (z : List Bool) (hz : ValidPermutationTriple z)
    (hb : inputIsBalanced z) (p : ℕ) (Q : CubeIndex (inputDimension z) p) :
    rationalRowSumMax (cubeCenterCoefficientData z p Q).linear ≤
      (coverBound (inputDimension z) : ℚ) + 1 := by
  have hdata := cubeCenterCoefficientData_accurate z hz hb p Q
  have hnorm := norm_dyadic_jacobian_le (p := p) (inputPermutation 0 z hz)
    (inputPermutation 1 z hz) (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)
    (fun i => (dyadicCubeCenter (inputDimension z) p Q i : ℝ)) (cubeCenterCoefficientData z p Q)
    (by simpa only [dyadicCubeEvalError, Rat.cast_inv, Rat.cast_pow, Rat.cast_ofNat] using hdata)
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_add, Rat.cast_natCast, Rat.cast_one, cast_rationalRowSumMax]
  exact hnorm

/-- The polynomial-time discrepancy list covers every upper-minus-lower witness. -/
theorem discrepancyIntervals_spec :
  (∀ (Z X : List Bool → List Bool) (P : List Bool → ℕ), Z ∈ FP → X ∈ FP → UnaryFn P →
    (fun y => dyadicSlabTable (Z y) (P y)
      (fixedFields (P y) (coordinateDimension (inputDimension (Z y))) (X y))) ∈ FP) ∧
  ∀ (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)
    (hn : 2 ≤ inputDimension z) (p : ℕ) (Q : CubeIndex (inputDimension z) p),
    let n := inputDimension z
    let d := coordinateDimension n
    let h := dyadicCubeSide p
    let K := coverBound n
    let coeffs := cubeCenterCoefficientData z p
    let data := coeffs Q
    let hpos : 0 < n := le_trans (by decide : 1 ≤ 2) hn
    let L := dyadicDiscrepancySlabs p hpos data
    DyadicMeshAdmissible n p →
    DyadicSlabTableRepresents z p Q hpos ∧ L.length ≤ 2 * d ∧
    (∀ t ∈ CompactIncidence.targetBox n, ∀ slot : Fin (coefficientCap n),
      (Q, slot) ∈ dyadicUpperWitnesses coeffs t → (Q, slot) ∉ dyadicLowerWitnesses coeffs t →
      t ∈ dyadicCubeOuter p data ∧
      ‖t - data.realValue‖ ≤ ((K : ℝ) + 1) * (h : ℝ) ∧
      ∃ S ∈ L, t ∈ S.realCast.region data.realValue) ∧
    ∀ S ∈ L, IsFirstAbsMax S.row S.pivot ∧ S.row S.pivot ≠ 0 ∧ S.lower ≤ S.upper ∧
      ∀ x : Fin d → ℝ,
        let f := data.realValue
        let T := S.realCast
        (x T.pivot ∈ Icc (T.pivotLower f x) (T.pivotUpper f x) ↔
          T.lower ≤ T.row ⬝ᵥ (x - f) ∧ T.row ⬝ᵥ (x - f) ≤ T.upper) ∧
        T.pivotUpper f x - T.pivotLower f x = ((S.upper - S.lower) / |S.row S.pivot| : ℚ) ∧
        T.pivotUpper f x - T.pivotLower f x ≤
          8 * d * ((K : ℝ) + 1) ^ 2 * ((h : ℝ) * Real.sqrt (h : ℝ)) := by
  refine ⟨fun _ _ _ => dyadicSlabTable_mem_FP, ?_⟩
  intro z hz hb hn p Q
  dsimp only
  intro hm
  let n := inputDimension z
  have hA := cubeCenterRowNorm_le z hz hb p Q
  obtain ⟨hlen, hcover, hwidth⟩ := dyadicDiscrepancySlabs_spec
    (by omega : 0 < n) (cubeCenterCoefficientData z p Q) hm hA
  refine ⟨dyadicSlabTable_encodes z p Q (by omega), hlen, ?_, ?_⟩
  · intro t _ slot hupper hlower
    have hU := (mem_dyadicUpperWitnesses _ t (Q, slot)).mp hupper
    exact ⟨hU.2.1, hcover t hU.2.1 (fun hgood hin => hlower
      ((mem_dyadicLowerWitnesses _ t (Q, slot)).mpr ⟨hU, hgood, hin⟩))⟩
  · intro S hS
    obtain ⟨hp, hnz, horder, hw⟩ := hwidth S hS
    refine ⟨hp, hnz, horder, fun x => ⟨?_, pivot_width_realCast _ _ _ horder, hw x⟩⟩
    apply S.realCast.mem_pivotInterval_iff
    · change (S.lower : ℝ) ≤ (S.upper : ℝ)
      exact_mod_cast horder
    · change (S.row S.pivot : ℝ) ≠ 0
      exact_mod_cast hnz


end Sandwich
