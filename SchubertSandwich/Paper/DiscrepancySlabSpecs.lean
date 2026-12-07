import SchubertSandwich.Paper.DiscrepancyIntervals
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv

/-! # Row intervals for the three discrepancy lists -/

namespace Sandwich

open CubeCovers CubeCovers.DiscrepancySlab Matrix
open scoped BigOperators

/-- (I1): a failed inverse test gives one symmetric interval in the normal row. -/
theorem discrepancyOuterSlab {n p : ℕ} (hn : 0 < n)
    (data : RationalAffineData (coordinateDimension n)) :
    let h := dyadicCubeSide p
    let K : ℚ := coverBound n
    let ε := K * h ^ 2 / 4
    let ν := LinearProgramming.slabNormal data.linear
    let b := h / 2 * (∑ i, |(ν ᵥ* data.linear) i|) + ε * ∑ i, |ν i|
    ¬data.RationalGood (dyadicCubeEvalError p) K h →
    ∃ S, dyadicDiscrepancySlabs p hn data = [S] ∧
      S.row = ν ∧ S.lower = -b ∧ S.upper = b := by
  intro h K ε ν b hbad
  exact ⟨bad data ν h K ε (firstAbsMaxIndex (coordinateDimension_pos hn) ν),
    by rw [dyadicDiscrepancySlabs, discrepancySlabList, ite_eq_right hbad], rfl, rfl, rfl⟩

/-- (I2): every inverse row is followed immediately by its negative. -/
theorem discrepancySignedRows {n p : ℕ} (hn : 0 < n)
    (data : RationalAffineData (coordinateDimension n)) :
    let d := coordinateDimension n
    let h := dyadicCubeSide p
    let K : ℚ := coverBound n
    let ε := K * h ^ 2 / 4
    let N := data.inverseNorm
    let L := dyadicDiscrepancySlabs p hn data
    data.RationalGood (dyadicCubeEvalError p) K h → N ^ 2 * h ≤ 1 →
    L.length = 2 * d ∧ ∀ k : Fin (2 * d), ∃ S,
      L[k.val]? = some S ∧
      S.row = signedInverseRow data (signedSlabRow k) (decide (k.val % 2 = 1)) ∧
      S.lower = h / 2 - 2 * N * ε ∧ S.upper = h / 2 + N * ε := by
  intro d h K ε N L hg hsmall
  have hL : L = signedSlabList (coordinateDimension_pos hn) data h K ε := by
    change dyadicDiscrepancySlabs p hn data = _
    rw [dyadicDiscrepancySlabs, discrepancySlabList, ite_eq_left hg, ite_eq_left hsmall]
  rw [hL]
  refine ⟨List.length_ofFn, fun k => ?_⟩
  let row := signedSlabRow k
  let negative := decide (k.val % 2 = 1)
  let pivot := firstAbsMaxIndex (coordinateDimension_pos hn) (signedInverseRow data row negative)
  exact ⟨goodSmall data h K ε row negative pivot,
    by rw [signedSlabList, List.getElem?_ofFn, dite_eq_left k.isLt], rfl, rfl, rfl⟩

/-- (I3): the first row attaining the inverse norm gives the unique symmetric interval. -/
theorem discrepancyLargestRow {n p : ℕ} (hn : 0 < n)
    (data : RationalAffineData (coordinateDimension n)) :
    let h := dyadicCubeSide p
    let K : ℚ := coverBound n
    let ε := K * h ^ 2 / 4
    let N := data.inverseNorm
    let A := rationalMatrixInverse data.linear
    data.RationalGood (dyadicCubeEvalError p) K h → 1 < N ^ 2 * h →
    ∃ j S, dyadicDiscrepancySlabs p hn data = [S] ∧
      IsFirstAbsMax (fun j => ∑ i, |A j i|) j ∧
      S.row = A j ∧ S.lower = -(h / 2 + N * ε) ∧ S.upper = h / 2 + N * ε := by
  intro h K ε N A hg hlarge
  let hd := coordinateDimension_pos hn
  let j := firstAbsMaxIndex hd fun j => ∑ i, |A j i|
  refine ⟨j, maximalInverseSlab hd data h K ε, ?_, firstAbsMaxIndex_spec hd _, rfl, rfl, rfl⟩
  rw [dyadicDiscrepancySlabs, discrepancySlabList, ite_eq_left hg, ite_eq_right hlarge.not_ge]

/-- Subtracting the source center from the inverse affine value gives the inverse-row action. -/
theorem discrepancyAffineInverse {d : ℕ} (data : RationalAffineData d)
    (hdet : data.linear.det ≠ 0) (q t : Fin d → ℝ) :
    let T := AffineEquiv.ofLinearEquiv (data.realEquiv hdet).toLinearEquiv q data.realValue
    T.symm t - q = data.realInverse (t - T q) := by
  dsimp only
  have hcenter :
      AffineEquiv.ofLinearEquiv (data.realEquiv hdet).toLinearEquiv q data.realValue q =
        data.realValue := by simp
  rw [hcenter]
  change (data.realInverse (t - data.realValue) + q) - q =
    data.realInverse (t - data.realValue)
  exact add_sub_cancel_right _ _

/-- The signed inverse row has unit row-action norm and the paper's pivot lower bound. -/
theorem discrepancySignedRowBound {n : ℕ} (data : RationalAffineData (coordinateDimension n))
    (hdet : data.linear.det ≠ 0)
    (hA : rationalRowSumMax data.linear ≤ (coverBound n : ℚ) + 1)
    (j pivot : Fin (coordinateDimension n)) (negative : Bool) :
    let ν := signedInverseRow data j negative
    let M : ℚ := (coverBound n : ℚ) + 1
    IsFirstAbsMax ν pivot →
      (1 : ℚ) = ∑ i, |(ν ᵥ* data.linear) i| ∧
      (∑ i, |(ν ᵥ* data.linear) i|) ≤ (∑ i, |ν i|) * rationalRowSumMax data.linear ∧
      (∑ i, |ν i|) * rationalRowSumMax data.linear ≤
        coordinateDimension n * |ν pivot| * M := by
  intro ν M hp
  obtain ⟨h1, h2, h3⟩ := inverseRow_absSum_bounds data.linear hdet
    (rationalRowSumMax data.linear) (rowSum_le_rationalRowSumMax data.linear)
    (rationalRowSumMax_nonneg _) j pivot negative
    (by simpa only [ν, signedInverseRow, rationalMatrixInverse_eq_inv] using hp)
  simp only [← rationalMatrixInverse_eq_inv data.linear] at h1 h2 h3
  refine ⟨h1, h2, h3.trans ?_⟩
  exact mul_le_mul_of_nonneg_left hA (by positivity)

end Sandwich
