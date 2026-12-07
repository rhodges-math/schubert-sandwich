import SchubertSandwich.Paper.RawEventSemantics
import SchubertSandwich.Paper.AffineNormBounds
import SchubertSandwich.Paper.SourceCenterAccuracy
import SchubertSandwich.Paper.CompressionParameters
import SchubertSandwich.CubeCovers.DiscrepancyCover
import SchubertSandwich.CubeCovers.DiscrepancyIntervals
import SchubertSandwich.CubeCovers.DiscrepancyList

/-! # Rational discrepancy descriptors for accepted upper witnesses

The coefficient record selects one of the bad, small-inverse, and large-inverse slabs.
An upper witness rejected by the lower predicate belongs to one of these descriptors.
Its first maximal pivot and the common width bound permit the short grid encoding.
-/

namespace Sandwich

open CubeCovers CubeCovers.DiscrepancySlab Matrix
open scoped BigOperators

/-- The rational slab selected by conditioning and inverse size, with a row and its pivot. -/
noncomputable def compressionCoverageSlab (n s : ℕ)
    (data : RationalAffineData (coordinateDimension n))
    (row : Fin (coordinateDimension n)) (negative : Bool)
    (pivot : Fin (coordinateDimension n)) : DiscrepancySlab ℚ (coordinateDimension n) :=
  discrepancySlabAt data (sourceMesh n s) (coverBound n) (targetMesh n s)
    (LinearProgramming.slabNormal data.linear) row negative pivot

/-- A descriptor contains its rational target and satisfies the short-grid packing bounds. -/
structure CompressionCoverageCertificate (n s : ℕ)
    (data : RationalAffineData (coordinateDimension n)) (t : Fin (coordinateDimension n) → ℚ)
    (row : Fin (coordinateDimension n)) (negative : Bool)
    (pivot : Fin (coordinateDimension n)) : Prop where
  /-- The pivot is the first coordinate attaining the maximal row magnitude. -/
  first : IsFirstAbsMax (compressionCoverageSlab n s data row negative pivot).row pivot
  /-- Division by the selected pivot is defined. -/
  nonzero : (compressionCoverageSlab n s data row negative pivot).row pivot ≠ 0
  /-- The signed row interval has increasing endpoints. -/
  ordered : (compressionCoverageSlab n s data row negative pivot).lower ≤
    (compressionCoverageSlab n s data row negative pivot).upper
  /-- The target belongs to the exact rational region. -/
  member : t ∈ (compressionCoverageSlab n s data row negative pivot).region data.value
  /-- The ambient coordinate radius fits the ordinary offset fields. -/
  radius : ((compressionCoverageSlab n s data row negative pivot).radius : ℝ) ≤
    ((coverBound n : ℝ) + 1) * (sourceMesh n s : ℝ)
  /-- The pivot interval fits the compressed offset field. -/
  width : (((compressionCoverageSlab n s data row negative pivot).pivotUpper data.value t -
    (compressionCoverageSlab n s data row negative pivot).pivotLower data.value t : ℚ) : ℝ) ≤
    (slabWidthFactor n : ℝ) * ((sourceMesh n s : ℝ) * Real.sqrt (sourceMesh n s))

/-- The common real width is exactly the paper's dimension-dependent slab factor. -/
theorem discrepancyWidthBound_eq (n s : ℕ) :
    discrepancyWidthBound (coordinateDimension n) (coverBound n) (sourceMesh n s) =
      (slabWidthFactor n : ℝ) * ((sourceMesh n s : ℝ) * Real.sqrt (sourceMesh n s)) := by
  simp only [discrepancyWidthBound, slabWidthFactor, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  ring

/-- Every descriptor uses the same rational ambient radius. -/
theorem compressionCoverageSlab_radius (n s : ℕ)
    (data : RationalAffineData (coordinateDimension n)) (row negative pivot) :
    (compressionCoverageSlab n s data row negative pivot).radius =
      ((coverBound n : ℚ) + 1) * sourceMesh n s := by
  classical
  simp only [compressionCoverageSlab, discrepancySlabAt]
  split_ifs <;> rfl

/-- Conditioning agrees exactly between the rational record and its real affine map. -/
theorem cubeGood_iff_rationalGood (n s : ℕ)
    (data : RationalAffineData (coordinateDimension n)) :
    cubeGood (s := s) data ↔
      data.RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) := by
  exact data.good_cast_iff _ _ _

/-- A real slab certificate descends to the exact rational packing inequalities. -/
theorem compressionCoverageCertificate_of_real {n s : ℕ}
    (data : RationalAffineData (coordinateDimension n)) (t : Fin (coordinateDimension n) → ℚ)
    (row negative pivot)
    (hp : IsFirstAbsMax (compressionCoverageSlab n s data row negative pivot).row pivot)
    (hnz : (compressionCoverageSlab n s data row negative pivot).row pivot ≠ 0)
    (ho : (compressionCoverageSlab n s data row negative pivot).lower ≤
      (compressionCoverageSlab n s data row negative pivot).upper)
    (ht : (fun i => (t i : ℝ)) ∈
      (compressionCoverageSlab n s data row negative pivot).realCast.region data.realValue)
    (hw : (compressionCoverageSlab n s data row negative pivot).realCast.pivotUpper
      data.realValue (fun i => (t i : ℝ)) -
      (compressionCoverageSlab n s data row negative pivot).realCast.pivotLower
      data.realValue (fun i => (t i : ℝ)) ≤
        discrepancyWidthBound (coordinateDimension n) (coverBound n) (sourceMesh n s)) :
    CompressionCoverageCertificate n s data t row negative pivot := by
  refine ⟨hp, hnz, ho, (mem_region_realCast_iff _ _ _).mp ht, ?_, ?_⟩
  · rw [compressionCoverageSlab_radius]
    push_cast
    rfl
  · change (compressionCoverageSlab n s data row negative pivot).realCast.pivotUpper
        (fun i => (data.value i : ℝ)) (fun i => (t i : ℝ)) -
      (compressionCoverageSlab n s data row negative pivot).realCast.pivotLower
        (fun i => (data.value i : ℝ)) (fun i => (t i : ℝ)) ≤ _ at hw
    rw [pivotUpper_realCast, pivotLower_realCast, ← Rat.cast_sub,
      discrepancyWidthBound_eq] at hw
    exact hw

/-- Any qualifying signed inverse row gives a valid small-case compression descriptor. -/
theorem goodSmall_compressionCoverage {n s : ℕ}
    (data : RationalAffineData (coordinateDimension n)) (t : Fin (coordinateDimension n) → ℚ)
    (hg : cubeGood (s := s) data)
    (hsmall : data.inverseNorm ^ 2 * sourceMesh n s ≤ 1)
    (hA : rationalRowSumMax data.linear ≤ (coverBound n : ℚ) + 1)
    (houter : (fun i => (t i : ℝ)) ∈ cubeOuter (s := s) data)
    (row : Fin (coordinateDimension n)) (negative : Bool) (pivot : Fin (coordinateDimension n))
    (hp : IsFirstAbsMax (signedInverseRow data row negative) pivot)
    (hcut : goodCutoff data (sourceMesh n s)
      ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) ≤
        signedInverseRow data row negative ⬝ᵥ (t - data.value)) :
    CompressionCoverageCertificate n s data t row negative pivot := by
  classical
  have hgr := (cubeGood_iff_rationalGood n s data).mp hg
  have hout : (fun i => (t i : ℝ)) ∈ inverseBox data.realValue (data.realEquiv hg.1)
      ((sourceMesh n s : ℝ) / 2) (((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4 : ℚ) : ℝ) := by
    simpa [cubeOuter_eq, hg, cubeError] using houter
  have hbox := good_outer_ambient data hg.1 (sourceMesh n s) (coverBound n)
    (targetMesh n s) ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4)
    (le_of_lt (sourceMesh_pos n s)) (by positivity) (le_of_lt (targetMesh_pos n s))
    rfl hgr.2 hA hout
  have hu := inverseBox_bound data hg.1 (sourceMesh n s)
    ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) hout
  have hcoord : (fun i => (signedInverseRow data row negative i : ℝ)) ⬝ᵥ
      ((fun i => (t i : ℝ)) - data.realValue) ≤
        ‖data.realInverse ((fun i => (t i : ℝ)) - data.realValue)‖ := by
    rw [signedInverseRow_dot_real]
    have hc := norm_le_pi_norm (data.realInverse
      ((fun i => (t i : ℝ)) - data.realValue)) row
    cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true]
    · exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hc)
    · exact (neg_le_abs _).trans (by simpa only [Real.norm_eq_abs] using hc)
  have hmem : (fun i => (t i : ℝ)) ∈
      (goodSmall data (sourceMesh n s) (coverBound n)
        ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) row negative pivot).realCast.region
          data.realValue := by
    refine ⟨hbox, ?_, hcoord.trans hu⟩
    change (goodCutoff data (sourceMesh n s)
      ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) : ℝ) ≤ _
    simpa only [realCast, goodSmall, dotProduct, Pi.sub_apply,
      RationalAffineData.realValue, Rat.cast_sum,
      Rat.cast_mul, Rat.cast_sub] using (Rat.cast_le (K := ℝ)).mpr hcut
  have horder := hmem.2.1.trans hmem.2.2
  have hw := goodSmall_width_le data hg.1 (sourceMesh n s) (coverBound n)
    ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) (le_of_lt (sourceMesh_pos n s))
    (by positivity) rfl (fun i => (rowSum_le_rationalRowSumMax data.linear i).trans hA)
    hsmall row pivot negative hp data.realValue (fun i => (t i : ℝ))
  apply compressionCoverageCertificate_of_real data t row negative pivot
  all_goals
    simp only [compressionCoverageSlab, discrepancySlabAt, ite_eq_left hgr, ite_eq_left hsmall]
  · exact hp
  · exact hp.ne_zero (signedInverseRow_ne_zero data hg.1 row negative)
  · dsimp only [realCast, goodSmall] at horder ⊢
    exact_mod_cast horder
  · exact hmem
  · exact hw

end Sandwich
