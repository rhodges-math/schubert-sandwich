import SchubertSandwich.Paper.PredicateScalars
import SchubertSandwich.Paper.CubePredicates
import SchubertSandwich.Paper.IntegerCubeTests
import SchubertSandwich.Paper.IntegerOuterGeometry
import SchubertSandwich.Paper.IntegerSlabGeometry
import SchubertSandwich.LinearProgramming.Matrix.RowReductionNumerators

/-! # Exact integer membership in the two affine enclosures -/

namespace Sandwich

open CubeCovers LinearProgramming Matrix

/-- The common-denominator affine radius is the exact error used by the predicates. -/
theorem cubeError_eq_predicate_fraction (n s : ℕ) :
    cubeError n s = (predicateErrorNum n s : ℝ) / predicateDenominator n s := by
  have h := congrArg (fun q : ℚ => (q : ℝ)) (predicate_error_rational n s)
  simpa only [cubeError, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat,
    Rat.cast_natCast] using h

section Coefficients

variable (n s : ℕ) (B : ℕ → ℕ → ℤ) (V : ℕ → ℤ) (M : ℤ)

local notation "D" => (predicateDenominator n s : ℤ)
local notation "d" => coordinateDimension n
local notation "cubeData" => RationalAffineData.ofIntegerData D
  (Matrix.of fun i j : Fin d => B i j) (fun i : Fin d => V i) M
local notation "targetPoint" => fun T : ℕ → ℤ => fun i : Fin d =>
  (((T i : ℚ) / (D : ℚ) : ℚ) : ℝ)

/-- Clearing the common positive denominator gives the exact retention comparison. -/
theorem cubeRetained_iff_integer : cubeRetained cubeData ↔ integerCubeRetained n s M := by
  have hD : (0 : ℚ) < (D : ℚ) := by exact_mod_cast predicateDenominator_pos n s
  change (M : ℚ) / (D : ℚ) ≤ 1 ↔ M ≤ D
  rw [div_le_iff₀ hD, one_mul]
  norm_cast

/-- The full-mesh conditioning test is the existing safe integer inverse predicate. -/
theorem cubeGood_iff_integer :
    cubeGood (s := s) cubeData ↔
      integerCubeGood n s B := by
  change (cubeData).Good (targetMesh n s : ℝ) (coverBound n : ℝ) (sourceMesh n s : ℝ) ↔
    inverseGoodTest B d D (predicateGoodNum n s) D
  have hD : (0 : ℤ) < D := by exact_mod_cast predicateDenominator_pos n s
  have hbudget : targetMesh n s + (coverBound n : ℚ) * sourceMesh n s =
      ((predicateGoodNum n s : ℤ) : ℚ) / (D : ℚ) := by
    simpa only [Int.cast_natCast] using predicate_good_budget_eq n s
  have hK : (coverBound n : ℝ) = ((coverBound n : ℚ) : ℝ) := by rw [Rat.cast_natCast]
  rw [hK, (cubeData).good_cast_iff,
    rationalGood_iff_integer_rows cubeData B D (ne_of_gt hD) (fun _ _ => rfl)
      (targetMesh n s) (coverBound n) (sourceMesh n s) (predicateGoodNum n s) D hD
      (by exact_mod_cast Nat.zero_le (predicateGoodNum n s)) hbudget]
  unfold inverseGoodTest
  apply and_congr_right
  intro hdet
  rw [safeInverseDen_of_regular B d hdet]
  simp_rw [safeInverseRowSum_of_regular B d D _ hdet]
  exact Iff.symm Nat.forall_lt_iff_fin

/-- The good enclosure uses the closed inverse comparison at the common denominator. -/
theorem mem_cubeOuter_good_iff_integer (T : ℕ → ℤ) (hg : cubeGood (s := s) cubeData) :
    targetPoint T ∈ cubeOuter (s := s) cubeData ↔
      inverseOuterTest B d D (predicateRadiusNum n s) (predicateErrorNum n s)
        (fun i => T i - V i) := by
  have hD : (0 : ℤ) < D := by exact_mod_cast predicateDenominator_pos n s
  have hR : (0 : ℤ) ≤ (predicateRadiusNum n s : ℤ) := Nat.cast_nonneg _
  have hE : (0 : ℤ) ≤ (predicateErrorNum n s : ℤ) := Nat.cast_nonneg _
  rw [cubeOuter_eq, dite_eq_left hg, predicate_radius_cast_eq, cubeError_eq_predicate_fraction]
  simpa only [Int.cast_natCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast] using
    mem_inverseBox_iff_integer cubeData B D hD (fun _ _ => rfl) hg.1 V T
      (fun _ => rfl) (predicateRadiusNum n s) (predicateErrorNum n s) hR hE

/-- A positive common scale for the computed normal cancels from slab membership. -/
theorem mem_cubeOuter_bad_iff_integer (T L : ℕ → ℤ) (N : ℤ) (hN : 0 < N)
    (hb : ¬cubeGood (s := s) cubeData)
    (hL : ∀ i : Fin d, slabNormal (cubeData).linear i = (L i : ℚ) / (N : ℚ)) :
    targetPoint T ∈ cubeOuter (s := s) cubeData ↔
      slabBoxTest d D (coverBound n + 1) (predicateRadiusNum n s)
        (predicateErrorNum n s) B L (fun i => T i - V i) := by
  have hD : (0 : ℤ) < D := by exact_mod_cast predicateDenominator_pos n s
  have hR : (0 : ℤ) ≤ (predicateRadiusNum n s : ℤ) := Nat.cast_nonneg _
  have hE : (0 : ℤ) ≤ (predicateErrorNum n s : ℤ) := Nat.cast_nonneg _
  have hK : (0 : ℤ) ≤ (coverBound n : ℤ) + 1 := by positivity
  have hf : (cubeData).realValue = fun i : Fin d => (V i : ℝ) / (D : ℝ) := by
    funext i
    change (((V i : ℚ) / (D : ℚ) : ℚ) : ℝ) = _
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  have hA : (cubeData).linear.map (algebraMap ℚ ℝ) =
      (Matrix.of fun i j : Fin d => (B i j : ℝ) / (D : ℝ)) := by
    ext i j
    change (((B i j : ℚ) / (D : ℚ) : ℚ) : ℝ) = _
    rw [Matrix.of_apply]
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  have hnormal : (fun i : Fin d => (slabNormal (cubeData).linear i : ℝ)) =
      fun i : Fin d => (L i : ℝ) / (N : ℝ) := by
    funext i
    rw [hL, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
  rw [cubeOuter_eq, dite_eq_right hb, predicate_radius_cast_eq, cubeError_eq_predicate_fraction]
  dsimp only
  rw [hf, hA, hnormal]
  simpa only [Int.cast_natCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast,
    Int.cast_add, Int.cast_one]
    using (@mem_slabBox_iff_integer d B L V T D N ((coverBound n : ℤ) + 1)
      (predicateRadiusNum n s) (predicateErrorNum n s) hD hN hK hR hE)

/-- The two outer shapes together give the exact integer outer predicate. -/
theorem mem_cubeOuter_iff_integer (T : ℕ → ℤ) :
    targetPoint T ∈ cubeOuter (s := s) cubeData ↔
      integerCubeOuter n s B (fun i => T i - V i) := by
  have hc := cubeGood_iff_integer n s B V M
  by_cases hg : cubeGood (s := s) cubeData
  · rw [mem_cubeOuter_good_iff_integer n s B V M T hg]
    simp only [integerCubeOuter, hc.mp hg, true_and, not_true_eq_false, false_and, or_false]
  · have hb : ¬integerCubeGood n s B := fun h => hg (hc.mpr h)
    have hD : (0 : ℤ) < D := by exact_mod_cast predicateDenominator_pos n s
    let L := slabNormalNumerator B d D
    have hscale : ∃ N : ℤ, 0 < N ∧
        ∀ i : Fin d, slabNormal (cubeData).linear i = (L i : ℚ) / (N : ℚ) := by
      by_cases hd : 0 < d
      · exact ⟨slabNormalScale B d D, slabNormalScale_pos B d D hd hD,
          slabNormal_eq_num_div_scale B d D hd hD⟩
      · exact ⟨1, by decide, fun i => (hd (Nat.zero_lt_of_lt i.isLt)).elim⟩
    obtain ⟨N, hN, hL⟩ := hscale
    rw [mem_cubeOuter_bad_iff_integer n s B V M T L N hN hg hL]
    simp only [integerCubeOuter, hb, false_and, not_false_eq_true, true_and, false_or, L]

/-- The open core is precisely nonsingularity and the existing safe strict integer test. -/
theorem mem_cubeInner_iff_integer (T : ℕ → ℤ) :
    (fun i : Fin d => (((T i : ℚ) / (D : ℚ) : ℚ) : ℝ)) ∈ cubeInner (s := s) cubeData ↔
      (Matrix.of fun i j : Fin d => B i j).det ≠ 0 ∧
        inverseInnerTest B d D (predicateRadiusNum n s) (predicateErrorNum n s)
          (fun i => T i - V i) := by
  have hD : (0 : ℤ) < D := by exact_mod_cast predicateDenominator_pos n s
  have hE : (0 : ℤ) ≤ (predicateErrorNum n s : ℤ) := by
    exact_mod_cast Nat.zero_le (predicateErrorNum n s)
  have hdetiff := rationalAffine_det_iff cubeData B D (ne_of_gt hD) (fun _ _ => rfl)
  by_cases hB : (Matrix.of fun i j : Fin d => B i j).det ≠ 0
  · have hdet := hdetiff.mpr hB
    rw [cubeInner_eq, dite_eq_left hdet, predicate_radius_cast_eq, cubeError_eq_predicate_fraction]
    have hinner := (cubeData).mem_innerSet_cast_iff hdet
      (((predicateRadiusNum n s : ℤ) : ℚ) / (D : ℚ))
      (((predicateErrorNum n s : ℤ) : ℚ) / (D : ℚ))
      (fun i : Fin d => (T i : ℚ) / (D : ℚ))
    have hrows := rationalInner_iff_integer_rows cubeData B D hD (fun _ _ => rfl) hB
      V T (fun _ => rfl) (predicateRadiusNum n s) (predicateErrorNum n s) hE
    have hsafe : (cubeData).RationalInner
        (((predicateRadiusNum n s : ℤ) : ℚ) / (D : ℚ))
        (((predicateErrorNum n s : ℤ) : ℚ) / (D : ℚ))
        (fun i : Fin d => (T i : ℚ) / (D : ℚ)) ↔
        inverseInnerTest B d D (predicateRadiusNum n s) (predicateErrorNum n s)
          (fun i => T i - V i) := by
      simpa only [inverseInnerTest, Nat.forall_lt_iff_fin,
        safeInverseRowSum_of_regular B d D _ hB,
        safeInverseMulVecNum_of_regular B d D (fun i => T i - V i) _ hB,
        safeInverseDen_of_regular B d hB] using hrows
    have h := (hinner.trans hsafe).trans (and_iff_right hB).symm
    simpa only [Int.cast_natCast, Rat.cast_div, Rat.cast_natCast] using h
  · have hnot : ¬(cubeData).linear.det ≠ 0 := fun h => hB (hdetiff.mp h)
    simp only [cubeInner_eq, dite_eq_right hnot, Set.mem_empty_iff_false, hB, false_and]

/-- The geometric upper event is the exact integer test on the same guarded witness. -/
theorem mem_upperEvent_iff_integer
    (coeffs : SourceIndex n s → RationalAffineData d) (w : CoverWitness n s)
    (hdata : coeffs w.1 = cubeData) (T : ℕ → ℤ) :
    targetPoint T ∈ upperEvent coeffs w ↔ integerUpperAccept n s B V M T w.2.val := by
  change cubeRetained (coeffs w.1) ∧ targetPoint T ∈ cubeOuter (s := s) (coeffs w.1) ∧
    (¬cubeGood (s := s) (coeffs w.1) ∨ w.2.val = 0) ↔ _
  rw [hdata, cubeRetained_iff_integer, mem_cubeOuter_iff_integer, cubeGood_iff_integer]
  rfl

/-- In the lower event, conditioning already guarantees the inverse test is nonsingular. -/
theorem mem_lowerEvent_iff_integer
    (coeffs : SourceIndex n s → RationalAffineData d) (w : CoverWitness n s)
    (hdata : coeffs w.1 = cubeData) (T : ℕ → ℤ) :
    targetPoint T ∈ lowerEvent coeffs w ↔ integerLowerAccept n s B V M T w.2.val := by
  change targetPoint T ∈ upperEvent coeffs w ∧ cubeGood (s := s) (coeffs w.1) ∧
    targetPoint T ∈ cubeInner (s := s) (coeffs w.1) ↔ _
  rw [mem_upperEvent_iff_integer n s B V M coeffs w hdata T, hdata, cubeGood_iff_integer,
    mem_cubeInner_iff_integer]
  constructor
  · rintro ⟨hu, hg, _, hi⟩
    exact ⟨hu, hg, hi⟩
  · rintro ⟨hu, hg, hi⟩
    exact ⟨hu, hg, hg.1, hi⟩

/-- Decoding the target center agrees with its specified raw integer coordinate outputs. -/
theorem targetCenter_cast_eq_integer (target : TargetIndex n s) (T : ℕ → ℤ)
    (hT : ∀ i : Fin d, T i = predicateTargetNum n s (target i).val) :
    (fun i => (targetCenter n s target i : ℝ)) =
      (fun i : Fin d => (((T i : ℚ) / (D : ℚ) : ℚ) : ℝ)) := by
  funext i
  have hi : targetCenter n s target i = (T i : ℚ) / (D : ℚ) := by
    simpa only [hT i, Int.cast_natCast] using targetCenter_eq_predicate_fraction n s target i
  exact congrArg (fun q : ℚ => (q : ℝ)) hi

/-- At the computed target center, the integer and geometric upper tests agree. -/
theorem mem_upperEvent_target_iff_integer
    (coeffs : SourceIndex n s → RationalAffineData d) (w : CoverWitness n s)
    (hdata : coeffs w.1 = cubeData) (target : TargetIndex n s) (T : ℕ → ℤ)
    (hT : ∀ i : Fin d, T i = predicateTargetNum n s (target i).val) :
    (fun i => (targetCenter n s target i : ℝ)) ∈ upperEvent coeffs w ↔
      integerUpperAccept n s B V M T w.2.val := by
  rw [targetCenter_cast_eq_integer n s target T hT]
  exact mem_upperEvent_iff_integer n s B V M coeffs w hdata T

/-- At the same target center, the integer and geometric lower tests agree. -/
theorem mem_lowerEvent_target_iff_integer
    (coeffs : SourceIndex n s → RationalAffineData d) (w : CoverWitness n s)
    (hdata : coeffs w.1 = cubeData) (target : TargetIndex n s) (T : ℕ → ℤ)
    (hT : ∀ i : Fin d, T i = predicateTargetNum n s (target i).val) :
    (fun i => (targetCenter n s target i : ℝ)) ∈ lowerEvent coeffs w ↔
      integerLowerAccept n s B V M T w.2.val := by
  rw [targetCenter_cast_eq_integer n s target T hT]
  exact mem_lowerEvent_iff_integer n s B V M coeffs w hdata T

end Coefficients

end Sandwich
