import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityGradient
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.CompositionRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.LinearWords
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.GridMagnitude
import SchubertSandwich.PolynomialSystems.Elimination.StationarityPolynomial

/-! # Exact degree and interpolation budgets for the outer affine resultant -/

namespace PolynomialSystems

open MvPolynomial Matrix RelativizedClasses
open scoped Classical Polynomial

variable {A : Type*} [CommRing A] {n : ℕ}

/-- Each active resultant entry is zero or a coefficient of a single input column. -/
theorem affineResultantMatrix_entry_property (f : Fin n → MvPolynomial (Fin n) A) (d : ℕ)
    (u : Option (Fin n) → A) (P : A → Prop) (h0 : P 0)
    (hf : ∀ i e, P ((f i).coeff e)) (hu : ∀ i, P (u i))
    (row col : TruncatedExponent (Fin n) (affineResultantDegree n d)) :
    P (affineResultantMatrix f d u row col) := by
  have hLin (e : Fin n →₀ ℕ) : P ((resultantLinear u).coeff e) := by
    by_cases hz : e = 0
    · rw [hz, coeff_resultantLinear_zero]
      exact hu none
    by_cases hs : ∃ i, e = Finsupp.single i 1
    · obtain ⟨i, hi⟩ := hs
      rw [hi, coeff_resultantLinear_single]
      exact hu (some i)
    · rw [coeff_resultantLinear_other u e hz (fun i hi => hs ⟨i, hi⟩)]
      exact h0
  by_cases h : (resultantExcessCoordinates col.val d).Nonempty
  · rw [affineResultantMatrix_equation_entry f d u row col h]
    split
    · exact hf _ _
    · exact h0
  · rw [affineResultantMatrix_linear_entry f d u row col h]
    split
    · exact hLin _
    · exact h0

/-- Identity padding adds only unit and zero scalars. -/
theorem paddedAffineResultant_entry_property (base : ℕ) (f : Fin n → MvPolynomial (Fin n) A)
    (d : ℕ) (u : Option (Fin n) → A) (P : A → Prop)
    (h0 : P 0) (h1 : P 1) (hf : ∀ i e, P ((f i).coeff e)) (hu : ∀ i, P (u i))
    (row col : Fin (base ^ n)) : P (paddedAffineResultantMatrix base f d u row col) := by
  unfold paddedAffineResultantMatrix
  split
  · split
    · exact affineResultantMatrix_entry_property f d u P h0 hf hu _ _
    · exact h0
  · split
    · exact h0
    · split
      · exact h1
      · exact h0

/-- The determinant of the truncated matrix gives the height contribution,
independently of the identity padding. -/
abbrev outerPencilDeterminantBits (n degree flatDegree flatBits : ℕ) : ℕ :=
  let N := resultantMatrixBound n (degree - 1)
  N * N + (flatDegree + flatBits + 2) * N

/-- Add the consecutive-grid evaluation growth to the determinant height. -/
abbrev outerPencilSampleBits (n b degree flatDegree flatBits base : ℕ) : ℕ :=
  outerPencilDeterminantBits n degree flatDegree flatBits + (base ^ (n + 1 + (b + 2))) ^ 2

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Matrix
open scoped Polynomial

private abbrev Flat (n : ℕ) := MvPolynomial (Fin n) ℤ

/-- Degrees and heights of the stationary input certify the exact padded
outer determinant, using its unpadded order for the mathematical bounds. -/
theorem OuterPencilResultantBounds.ofFlatBounds {n b degree flatDegree flatBits base : ℕ}
    (p : MvPolynomial (Fin n) ((Flat b)[X])) (hBase : 1 < base)
    (hTruncation : affineResultantDegree n (degree - 1) < base)
    (hPerturbation : degree ≤ flatDegree) (hSpace : WithinExponent flatBits n)
    (hp : (flattenStationarity n b p).totalDegree ≤ flatDegree)
    (hW : WithinExponent flatBits ((intMagnitudeMeasure.mvCoefficients (Fin (n + b + 1))).weight
      (flattenStationarity n b p)))
    (hDet : resultantMatrixBound n (degree - 1) * (flatDegree + 1) < base) :
    OuterPencilResultantBounds base degree (outerPencilSampleBits n b degree flatDegree flatBits
      base) p := by
  let perturbation : MvPolynomial (Fin n) (Flat b) := negativePurePowers degree
  let R := Flat (n + 1 + (b + 2))
  let D := intMagnitudeMeasure.mvCoefficients (Fin (n + 1 + (b + 2)))
  let f := flatGradientEquations p perturbation
  let u := flatGradientLinearForm n b
  let t := degree - 1
  let E := flatDegree + flatBits + 2
  let N := resultantMatrixBound n t
  let A := affineResultantMatrix f t u
  let A' := paddedAffineResultantMatrix base f t u
  let order := Fintype.card (TruncatedExponent (Fin n) (affineResultantDegree n t))
  have hPert := flattenStationarity_purePowers_bounds n b degree
  have hCoeff (i : Fin n) (e : Fin n →₀ ℕ) :
      ((f i).coeff e).totalDegree ≤ flatDegree + 1 ∧ WithinExponent E (D.weight ((f i).coeff e)) :=
    flatGradientEquationCoefficient_bounds p perturbation hp (hPert.1.trans hPerturbation) hW
      (hPert.2.trans hSpace) i e
  have hU (i : Option (Fin n)) : (u i).totalDegree = 1 ∧ D.weight (u i) = 1 := by
    change (flattenResultant n b (X i) : R).totalDegree = 1 ∧ D.weight (flattenResultant n b
      (X i)) = 1
    rw [flattenResultant_X]
    exact ⟨totalDegree_X _, intMagnitudeMeasure.mvWeight_X _⟩
  have hEntryDegree (i j) : (A i j).totalDegree ≤ flatDegree + 1 :=
    affineResultantMatrix_entry_property f t u (fun P => P.totalDegree ≤ flatDegree + 1)
      (by rw [totalDegree_zero]; exact Nat.zero_le _) (fun i e => (hCoeff i e).1)
      (fun j => (hU j).1.le.trans (Nat.succ_le_succ (Nat.zero_le _))) i j
  have hEntryWeight (i j) : WithinExponent E (D.weight (A i j)) :=
    affineResultantMatrix_entry_property f t u (fun P => WithinExponent E (D.weight P))
      (by rw [D.weight_zero]; exact Nat.zero_le _) (fun i e => (hCoeff i e).2)
      (fun j => by rw [(hU j).2]; exact WithinExponent.one _) i j
  have hOrder : order ≤ N := card_truncatedExponent_le _
  have hNE : 0 < N := Nat.pow_pos (Nat.succ_pos _)
  have hDegree : A.det.totalDegree < base :=
    ((totalDegree_det_le A (flatDegree + 1) hEntryDegree).trans
      (Nat.mul_le_mul_right _ hOrder)).trans_lt hDet
  have hWeight : WithinExponent (outerPencilDeterminantBits n degree flatDegree flatBits)
    (D.weight A.det) := by
    have hBound := D.weight_det_le A (2 ^ E) hEntryWeight
    have hExp := (WithinExponent.self order).factorial.mul ((show WithinExponent E (2 ^ E) from
      le_rfl).pow order)
    exact (hExp.narrow hBound).mono (Nat.add_le_add (Nat.mul_le_mul hOrder hOrder)
      (Nat.mul_le_mul_left _ hOrder))
  have hPad : A'.det = A.det := paddedAffineResultantMatrix_det hBase f t hTruncation u
  have hResult : flattenResultant n b
      (symbolicResultant (gradientPencil p perturbation) t) = A.det :=
    (flatGradientResultant_eq p perturbation t).symm
  have hE : flatDegree + 1 < base := (Nat.le_mul_of_pos_left _ hNE).trans_lt hDet
  constructor
  · intro i e
    exact (hCoeff i _).1.trans_lt hE
  · intro i j
    apply (paddedAffineResultant_entry_property base f t u
      (fun P => P.totalDegree ≤ flatDegree + 1) ?_ ?_ (fun i e => (hCoeff i e).1)
        (fun j => (hU j).1.le.trans (Nat.succ_le_succ (Nat.zero_le _))) i j).trans_lt hE
    · rw [totalDegree_zero]
      exact Nat.zero_le _
    · rw [totalDegree_one]
      exact Nat.zero_le _
  · rw [hResult]
    exact hDegree
  · intro i
    have hd' : A'.det.totalDegree < base := by rw [hPad]; exact hDegree
    have hw' : WithinExponent (outerPencilDeterminantBits n degree flatDegree flatBits)
      (D.weight A'.det) := by
      rw [hPad]
      exact hWeight
    exact radixGridSampleAbs_le base hBase A' hd' _ hw' i

end RelativizedClasses
