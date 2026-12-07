import SchubertSandwich.Paper.CompressionSelectorMath
import SchubertSandwich.Paper.CompressionSlabCoverage
import SchubertSandwich.Paper.CompressionCoverageRaw
import SchubertSandwich.Paper.IntegerCubePredicates

/-! # Rational meaning of the raw selector tests

The raw matrix and common denominator interpret the same affine record and target center.
Clearing the positive inverse denominator identifies both the row scan and its sign.
-/

noncomputable section

namespace Sandwich

open CubeCovers CompactIncidence Complexity LinearProgramming Matrix

attribute [local irreducible] inputRank inputDimension rawCoefficientMatrix rawCoefficientValue
  rawTargetNumerator rawPredicateWidth

variable (z : List Bool)

local notation "n" => inputRank (verifierData z)
local notation "s" => inputAccuracy (verifierData z)
local notation "d" => coordinateDimension n
local notation "D" => (predicateDenominator n s : ℤ)
local notation "B" => rawCoefficientMatrix z
local notation "V" => rawCoefficientValue z
local notation "T" => rawTargetNumerator z
local notation "data" => rawCoefficientData z
local notation "point" => targetCenter n s (targetIndexOfBits n s (verifierSeed z))

/-- The raw Good test is precisely rational conditioning of the interpreted record. -/
theorem compressionSelectorGood_iff :
    (data).RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) ↔
      inverseGoodTest B d D (predicateGoodNum n s) D := by
  rw [← cubeGood_iff_rationalGood n s data]
  exact cubeGood_iff_integer n s B V (rawCoefficientMarker z)

/-- The first selector tag is zero exactly on bad rational records. -/
theorem compressionSelectorTag_zero_iff : compressionSelectorTag z = 0 ↔
    ¬(data).RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) := by
  classical
  rw [compressionSelectorGood_iff z]
  unfold compressionSelectorTag compressionSlabCase
  dsimp only
  split_ifs <;> simp_all

private theorem selector_small_test (hn : 0 < n)
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) :
    (compressionInverseRowMax B d D) ^ 2 * (2 * (predicateRadiusNum n s : ℤ)) ≤
        (safeInverseDen B d) ^ 2 * D ↔ (data).inverseNorm ^ 2 * sourceMesh n s ≤ 1 := by
  have hD : 0 < D := by exact_mod_cast predicateDenominator_pos n s
  have hr := predicate_radius_eq n s
  have hmesh : sourceMesh n s =
      2 * ((predicateRadiusNum n s : ℤ) : ℚ) / (D : ℚ) := by
    push_cast
    calc
      _ = 2 * (sourceMesh n s / 2) := by ring
      _ = _ := by rw [hr]; ring
  have hi := compressionSlabSmall_iff (coordinateDimension_pos hn) data B D
    (predicateRadiusNum n s) hD (fun _ _ => rfl) hdet
  rwa [← hmesh] at hi

/-- The narrow tag is exactly Good together with the paper's rational `a² h ≤ 1` comparison. -/
theorem compressionSelectorTag_one_iff (hn : 0 < n) : compressionSelectorTag z = 1 ↔
    (data).RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) ∧
      (data).inverseNorm ^ 2 * sourceMesh n s ≤ 1 := by
  classical
  by_cases hg : (data).RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s)
  · have hi := (compressionSelectorGood_iff z).mp hg
    have hsmall := selector_small_test z hn hi.1
    by_cases hs : (data).inverseNorm ^ 2 * sourceMesh n s ≤ 1
    · have hc := hsmall.mpr hs
      simp [compressionSelectorTag, compressionSlabCase, hi, hc, hg, hs]
    · have hc := hsmall.not.mpr hs
      simp [compressionSelectorTag, compressionSlabCase, hi, hc, hg, hs]
  · have hi := (compressionSelectorGood_iff z).not.mp hg
    simp [compressionSelectorTag, compressionSlabCase, hi, hg]

/-- The wide tag is exactly Good and failure of the narrow rational comparison. -/
theorem compressionSelectorTag_two_iff (hn : 0 < n) : compressionSelectorTag z = 2 ↔
    (data).RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) ∧
      ¬(data).inverseNorm ^ 2 * sourceMesh n s ≤ 1 := by
  have hzero := compressionSelectorTag_zero_iff z
  have hone := compressionSelectorTag_one_iff z hn
  have hbound := compressionSelectorTag_le_two z
  constructor
  · intro ht
    have hg : (data).RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) := by
      by_contra hbad
      have := hzero.mpr hbad
      omega
    exact ⟨hg, fun hs => by have := hone.mpr ⟨hg, hs⟩; omega⟩
  · rintro ⟨hg, hs⟩
    have hnzero : compressionSelectorTag z ≠ 0 := fun ht => (hzero.mp ht) hg
    have hnone : compressionSelectorTag z ≠ 1 := fun ht => hs (hone.mp ht).2
    omega

/-- The raw target center is exactly the target numerator divided by the common denominator. -/
theorem compressionSelectorTarget_eq : point = fun i : Fin d => (T i : ℚ) / (D : ℚ) := by
  funext i
  rw [rawTargetNumerator_eq]
  exact targetCenter_eq_predicate_fraction n s _ i

/-- The inverse action word is the original rational inverse action after positive clearing. -/
theorem compressionSelectorAction_eq
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) (i : Fin d) :
    (rationalMatrixInverse (data).linear *ᵥ (point - (data).value)) i =
      (compressionSelectorAction z i : ℚ) / ((safeInverseDen B d : ℚ) * D) := by
  have hD : D ≠ 0 := by exact_mod_cast (predicateDenominator_pos n s).ne'
  have ha := rationalAffine_inverse_action data B D hD (fun _ _ => rfl) hdet
    V T (fun _ => rfl) i
  rw [← compressionSelectorTarget_eq z] at ha
  simpa only [compressionSelectorAction, safeInverseMulVecNum_of_regular B d D
    (fun j => T j - V j) i hdet, safeInverseDen_of_regular B d hdet] using ha

/-- The exact raw scan cutoff is the original rational cutoff after the same clearing. -/
theorem compressionSelectorCutoff_eq (hn : 0 < n)
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) :
    (compressionSelectorCutoff z : ℚ) = (safeInverseDen B d : ℚ) * D *
      DiscrepancySlab.goodCutoff data (sourceMesh n s)
        ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) := by
  have hD : D ≠ 0 := by exact_mod_cast (predicateDenominator_pos n s).ne'
  have hr := predicate_radius_eq n s
  have hmesh : sourceMesh n s =
      2 * ((predicateRadiusNum n s : ℤ) : ℚ) / (D : ℚ) := by
    push_cast
    calc
      _ = 2 * (sourceMesh n s / 2) := by ring
      _ = _ := by rw [hr]; ring
  have he := predicate_error_rational n s
  have hl := compressionSlabLower_eq_small (coordinateDimension_pos hn) data B D
    (predicateRadiusNum n s) (predicateErrorNum n s) hD (fun _ _ => rfl) hdet
  rw [← hmesh] at hl
  simpa only [compressionSelectorCutoff, Int.cast_natCast, ← he] using hl

end Sandwich
