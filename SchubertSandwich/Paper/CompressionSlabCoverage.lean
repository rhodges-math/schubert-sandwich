import SchubertSandwich.Paper.CompressionSlabTransport
import SchubertSandwich.Paper.CompressionCoverage
import SchubertSandwich.Paper.PredicateScalars
import SchubertSandwich.Paper.PrecisionMeshes

/-! # Agreement with the guarded rational discrepancy family

The common dyadic denominator and radius/error numerators identify the integer case selector
and all homogeneous fields with the sole rational family used by geometric coverage.
-/

noncomputable section

namespace Sandwich

open CubeCovers Complexity LinearProgramming Matrix
open scoped BigOperators Classical

/-- The cleared integer test is the rational inverse test at a common denominator. -/
theorem inverseGoodTest_iff_rationalGood {d : ℕ} (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D Budget : ℤ) (hD : 0 < D) (hBudget : 0 ≤ Budget)
    (hB : ∀ i j : Fin d, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (h K δ : ℚ) (hbudget : δ + K * h = (Budget : ℚ) / (D : ℚ)) :
    data.RationalGood δ K h ↔ inverseGoodTest B d D Budget D := by
  rw [rationalGood_iff_integer_rows data B D hD.ne' hB _ _ _ Budget D hD hBudget hbudget]
  constructor
  · rintro ⟨hdet, hrows⟩
    refine ⟨hdet, ?_⟩
    intro i hi
    rw [safeInverseRowSum_of_regular B d D i hdet, safeInverseDen_of_regular B d hdet]
    exact hrows ⟨i, hi⟩
  · rintro ⟨hdet, hrows⟩
    refine ⟨hdet, ?_⟩
    intro i
    have hi := hrows i i.isLt
    rwa [safeInverseRowSum_of_regular B d D i hdet, safeInverseDen_of_regular B d hdet] at hi

/-- The integer case distinguishes exactly the rational inverse and small-inverse tests. -/
theorem compressionSlabCase_eq_rational {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D R Budget : ℤ) (hD : 0 < D) (hBudget : 0 ≤ Budget)
    (hB : ∀ i j : Fin d, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (h K δ : ℚ) (hmesh : h = 2 * (R : ℚ) / (D : ℚ))
    (hbudget : δ + K * h = (Budget : ℚ) / (D : ℚ)) :
    compressionSlabCase B d D R Budget = if data.RationalGood δ K h then
      if data.inverseNorm ^ 2 * h ≤ 1 then 1 else 2 else 0 := by
  classical
  have hgood := inverseGoodTest_iff_rationalGood data B D Budget hD hBudget hB h K δ hbudget
  by_cases hg : data.RationalGood δ K h
  · have hG := hgood.mp hg
    have hs := compressionSlabSmall_iff hd data B D R hD hB hG.1
    rw [← hmesh] at hs
    unfold compressionSlabCase
    rw [ite_eq_left hg, ite_eq_left hG]
    by_cases hsmall : data.inverseNorm ^ 2 * h ≤ 1
    · rw [ite_eq_left (hs.mpr hsmall), ite_eq_left hsmall]
    · rw [ite_eq_right (hs.not.mpr hsmall), ite_eq_right hsmall]
  · simp only [compressionSlabCase, ite_eq_right hg, ite_eq_right (hgood.not.mp hg)]

/-- Clearing the inverse data preserves the first largest inverse row. -/
theorem compressionInverseRowArgmax_rational {d : ℕ} (hd : 0 < d)
    (data : RationalAffineData d) (B : ℕ → ℕ → ℤ) (D : ℤ) (hD : D ≠ 0)
    (hB : ∀ i j : Fin d, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (hdet : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) :
    IsFirstAbsMax (fun i => ∑ j, |rationalMatrixInverse data.linear i j|)
      ⟨argmaxIdx (safeInverseRowSum B d D) d, argmaxIdx_lt _ hd⟩ := by
  let j : Fin d := ⟨argmaxIdx (safeInverseRowSum B d D) d, argmaxIdx_lt _ hd⟩
  let row := fun k : Fin d => safeInverseRowSum B d D k
  let r := fun i : Fin d => ∑ k, |rationalMatrixInverse data.linear i k|
  let c := safeInverseDen B d
  have hc : (0 : ℚ) < c := by exact_mod_cast safeInverseDen_pos B d
  have hrow (i : Fin d) : (row i : ℚ) = (c : ℚ) * r i := by
    have hi := rationalAffine_inverse_rows data B D hD hB hdet i
    change r i = _ at hi
    have hi' : r i = (row i : ℚ) / c := by
      simpa only [row, c, safeInverseRowSum_of_regular B d D i hdet,
        safeInverseDen_of_regular B d hdet] using hi
    rw [hi']
    field_simp
  have hnn (i : Fin d) : 0 ≤ row i := by
    unfold row safeInverseRowSum
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  apply (compressionSlab_firstAbsMax_iff row r c hc hrow j).mp
  refine ⟨?_, ?_⟩
  · intro i
    rw [abs_of_nonneg (hnn i), abs_of_nonneg (hnn j)]
    exact le_argmaxIdx (safeInverseRowSum B d D) i.isLt
  · intro k hk
    by_contra hlt
    have hlt' : k.val < j.val := by omega
    apply not_of_lt_firstIdx hlt'
    intro i hi
    have h := hk ⟨i, hi⟩
    rwa [abs_of_nonneg (hnn ⟨i, hi⟩), abs_of_nonneg (hnn k)] at h

/-- Homogeneous integer slab data clear the rational inequalities at any chosen mesh. -/
theorem compressionSlabData_agrees_of_scalars {d : ℕ} (hd : 0 < d)
    (data : RationalAffineData d) (B : ℕ → ℕ → ℤ) (D R E K Budget : ℤ)
    (hD : 0 < D) (hBudget : 0 ≤ Budget)
    (hBQ : ∀ i j : Fin d, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (h δ : ℚ) (hmesh : h = 2 * (R : ℚ) / (D : ℚ))
    (he : (K : ℚ) * h ^ 2 / 4 = (E : ℚ) / (D : ℚ))
    (hbudget : δ + (K : ℚ) * h = (Budget : ℚ) / (D : ℚ))
    (row : Fin d) (negative : Bool) :
    let tag := compressionSlabCase B d D R Budget
    let S := compressionSlabData B d hd D R E K tag row negative
    let Q := discrepancySlabAt data h (K : ℚ) δ (slabNormal data.linear) row negative S.pivot
    ∃ c : ℚ, 0 < c ∧ (∀ i, (S.row i : ℚ) = c * Q.row i) ∧
      (S.lower : ℚ) = c * D * Q.lower ∧ (S.upper : ℚ) = c * D * Q.upper ∧
      (S.radius : ℚ) = (D : ℚ) * Q.radius := by
  classical
  let ε : ℚ := (K : ℚ) * h ^ 2 / 4
  let tag := compressionSlabCase B d D R Budget
  let S := compressionSlabData B d hd D R E K tag row negative
  let Q := discrepancySlabAt data h (K : ℚ) δ (slabNormal data.linear) row negative S.pivot
  change ∃ c : ℚ, 0 < c ∧ (∀ i, (S.row i : ℚ) = c * Q.row i) ∧
    (S.lower : ℚ) = c * D * Q.lower ∧ (S.upper : ℚ) = c * D * Q.upper ∧
    (S.radius : ℚ) = (D : ℚ) * Q.radius
  have hgood := inverseGoodTest_iff_rationalGood data B D Budget hD hBudget hBQ h (K : ℚ) δ hbudget
  have hRadius : (compressionSlabRadius K R : ℚ) = (D : ℚ) * ((K : ℚ) + 1) * h := by
    rw [compressionSlabRadius_eq D R K hD.ne', ← hmesh]
  by_cases hg : data.RationalGood δ (K : ℚ) h
  · have hIG := hgood.mp hg
    have hdet := hIG.1
    have hden : (0 : ℚ) < safeInverseDen B d := by exact_mod_cast safeInverseDen_pos B d
    have hsmalliff := compressionSlabSmall_iff hd data B D R hD hBQ hdet
    rw [← hmesh] at hsmalliff
    by_cases hs : data.inverseNorm ^ 2 * h ≤ 1
    · have htag : tag = 1 := by
        dsimp only [tag, compressionSlabCase]
        rw [ite_eq_left hIG, ite_eq_left (hsmalliff.mpr hs)]
      have hQ : Q = DiscrepancySlab.goodSmall data h (K : ℚ) ε row negative S.pivot := by
        simp only [Q, discrepancySlabAt, ite_eq_left hg, ite_eq_left hs, ε]
      refine ⟨safeInverseDen B d, hden, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [hQ]
        change (compressionSlabRow B d D tag row negative i : ℚ) = _
        rw [htag]
        exact compressionSlabRow_small_eq data B D hD.ne' hBQ hdet row i negative
      · rw [hQ]
        change (compressionSlabLower B d D R E tag : ℚ) = _
        rw [htag]
        have hl := compressionSlabLower_eq_small hd data B D R E hD.ne' hBQ hdet
        rw [← hmesh, ← he] at hl
        exact hl
      · rw [hQ]
        change (compressionSlabUpper B d D R E tag : ℚ) = _
        rw [htag]
        have hu := compressionSlabUpper_eq_good hd data B D R E hD.ne' hBQ hdet 1 (by omega)
        rw [← hmesh, ← he] at hu
        exact hu
      · rw [hQ]
        change (compressionSlabRadius K R : ℚ) = (D : ℚ) * (((K : ℚ) + 1) * h)
        simpa only [mul_assoc] using hRadius
    · have htag : tag = 2 := by
        dsimp only [tag, compressionSlabCase]
        rw [ite_eq_left hIG, ite_eq_right (hsmalliff.not.mpr hs)]
      have hQ : Q = DiscrepancySlab.goodLarge data h (K : ℚ) ε row S.pivot := by
        simp only [Q, discrepancySlabAt, ite_eq_left hg, ite_eq_right hs, ε]
      refine ⟨safeInverseDen B d, hden, ?_, ?_, ?_, ?_⟩
      · intro i
        rw [hQ]
        change (compressionSlabRow B d D tag row negative i : ℚ) = _
        rw [htag]
        exact compressionSlabRow_large_eq data B D hD.ne' hBQ hdet row i negative
      · rw [hQ]
        change (compressionSlabLower B d D R E tag : ℚ) = _
        rw [htag]
        have hl := compressionSlabLower_eq_large hd data B D R E hD.ne' hBQ hdet
        rw [← hmesh, ← he] at hl
        exact hl
      · rw [hQ]
        change (compressionSlabUpper B d D R E tag : ℚ) = _
        rw [htag]
        have hu := compressionSlabUpper_eq_good hd data B D R E hD.ne' hBQ hdet 2 (by omega)
        rw [← hmesh, ← he] at hu
        exact hu
      · rw [hQ]
        change (compressionSlabRadius K R : ℚ) = (D : ℚ) * (((K : ℚ) + 1) * h)
        simpa only [mul_assoc] using hRadius
  · have hIG := hgood.not.mp hg
    have htag : tag = 0 := by
      dsimp only [tag, compressionSlabCase]
      rw [ite_eq_right hIG]
    have hQ : Q = DiscrepancySlab.bad data (slabNormal data.linear) h (K : ℚ) ε S.pivot := by
      simp only [Q, discrepancySlabAt, ite_eq_right hg, ε]
    have hN : (0 : ℚ) < slabNormalScale B d D := by
      exact_mod_cast slabNormalScale_pos B d D hd hD
    have hDQ : (0 : ℚ) < D := by exact_mod_cast hD
    have hτ := compressionSlabBadRhs_eq hd data B D R E hD hBQ
    rw [← hmesh, ← he] at hτ
    refine ⟨(slabNormalScale B d D : ℚ) * D, mul_pos hN hDQ, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hQ]
      change (compressionSlabRow B d D tag row negative i : ℚ) = _
      rw [htag]
      exact compressionSlabRow_bad_eq hd data B D hD hBQ row negative i
    · rw [hQ]
      change (compressionSlabLower B d D R E tag : ℚ) = _
      rw [htag]
      simp only [compressionSlabLower, ite_true, Int.cast_neg, DiscrepancySlab.bad]
      rw [hτ]
      ring
    · rw [hQ]
      change (compressionSlabUpper B d D R E tag : ℚ) = _
      rw [htag]
      simp only [compressionSlabUpper, ite_true, DiscrepancySlab.bad]
      rw [hτ]
      ring
    · rw [hQ]
      change (compressionSlabRadius K R : ℚ) = (D : ℚ) * (((K : ℚ) + 1) * h)
      simpa only [mul_assoc] using hRadius

/-- The integer callable data agree with the rational coverage descriptor in every case. -/
theorem compressionSlabData_agrees_coverage (n s : ℕ) (hn : 0 < n)
    (data : RationalAffineData (coordinateDimension n)) (B : ℕ → ℕ → ℤ)
    (hB : ∀ i j, data.linear i j = (B i j : ℚ) / (predicateDenominator n s : ℚ))
    (row : Fin (coordinateDimension n)) (negative : Bool) :
    let d := coordinateDimension n
    let D : ℤ := predicateDenominator n s
    let R : ℤ := predicateRadiusNum n s
    let E : ℤ := predicateErrorNum n s
    let K : ℤ := coverBound n
    let tag := compressionSlabCase B d D R (predicateGoodNum n s)
    let S := compressionSlabData B d (coordinateDimension_pos hn) D R E K tag row negative
    let Q := compressionCoverageSlab n s data row negative S.pivot
    ∃ c : ℚ, 0 < c ∧ (∀ i, (S.row i : ℚ) = c * Q.row i) ∧
      (S.lower : ℚ) = c * D * Q.lower ∧ (S.upper : ℚ) = c * D * Q.upper ∧
      (S.radius : ℚ) = (D : ℚ) * Q.radius := by
  classical
  let d := coordinateDimension n
  let D : ℤ := predicateDenominator n s
  let R : ℤ := predicateRadiusNum n s
  let E : ℤ := predicateErrorNum n s
  let K : ℤ := coverBound n
  let Budget : ℤ := predicateGoodNum n s
  let h := sourceMesh n s
  let ε : ℚ := (coverBound n : ℚ) * h ^ 2 / 4
  let tag := compressionSlabCase B d D R Budget
  let S := compressionSlabData B d (coordinateDimension_pos hn) D R E K tag row negative
  let Q := compressionCoverageSlab n s data row negative S.pivot
  change ∃ c : ℚ, 0 < c ∧ (∀ i, (S.row i : ℚ) = c * Q.row i) ∧
    (S.lower : ℚ) = c * D * Q.lower ∧ (S.upper : ℚ) = c * D * Q.upper ∧
    (S.radius : ℚ) = (D : ℚ) * Q.radius
  have hd : 0 < d := coordinateDimension_pos hn
  have hD : 0 < D := by
    change (0 : ℤ) < predicateDenominator n s
    exact_mod_cast predicateDenominator_pos n s
  have hBQ : ∀ i j, data.linear i j = (B i j : ℚ) / (D : ℚ) := by
    simpa only [D, Int.cast_natCast] using hB
  have hr : h / 2 = (R : ℚ) / (D : ℚ) := by
    simpa only [h, R, D, Int.cast_natCast] using predicate_radius_eq n s
  have hmesh : h = 2 * (R : ℚ) / (D : ℚ) := by
    calc
      h = 2 * (h / 2) := by ring
      _ = 2 * ((R : ℚ) / (D : ℚ)) := by rw [hr]
      _ = _ := by ring
  have he : ε = (E : ℚ) / (D : ℚ) := by
    simpa only [ε, h, E, D, Int.cast_natCast] using predicate_error_rational n s
  have hbudget : targetMesh n s + (K : ℚ) * h = (Budget : ℚ) / (D : ℚ) := by
    simpa only [K, h, Budget, D, Int.cast_natCast] using predicate_good_budget_eq n s
  have hagree := compressionSlabData_agrees_of_scalars hd data B D R E K Budget hD (by positivity)
    hBQ h (targetMesh n s) hmesh he hbudget row negative
  simpa only [S, Q, tag, D, R, E, K, Budget, Int.cast_natCast, h, compressionCoverageSlab]
    using hagree

end Sandwich
