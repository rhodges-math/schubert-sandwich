import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.StationarityGram
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.Stationarity

/-! # The two terms of the flattened stationarity polynomial -/

namespace PolynomialSystems

open MvPolynomial Matrix
open scoped Classical

variable {n b m slots : ℕ} {K : Type*} [CommRing K]

private abbrev Coeff (b : ℕ) (K : Type*) [CommRing K] := Polynomial (MvPolynomial (Fin b) K)

/-- The active squares are formed from the same row bank as the gradients, omitting the
objective. -/
theorem activeRowSquares_eq_rowBank (f : MvPolynomial (Fin n) (Coeff b K))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b K))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    activeRowSquares g rows = ∑ i : Fin slots, (indexedGradientRow f g rows (some i)) ^ 2 := by
  unfold activeRowSquares
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : firstActiveRow rows i
  · rw [ite_eq_left h, indexedGradientRow, ite_eq_left (show activeGradientSlot rows
    (some i) from h)]
    rfl
  · rw [ite_eq_right h, indexedGradientRow, ite_eq_right (show ¬activeGradientSlot rows
    (some i) from h),
      zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- The stationarity computation adds the active squares to the determinant of the padded Gram
matrix. -/
theorem flatten_paddedStationarityPolynomial (f : MvPolynomial (Fin n) (Coeff b K))
    (g : LiftedSignTest (Fin m) → MvPolynomial (Fin n) (Coeff b K))
    (rows : Fin slots → Option (LiftedSignTest (Fin m))) :
    flattenStationarity n b (paddedStationarityPolynomial f g rows) =
      (flatStationarityGram f g rows).det +
        ∑ i : Fin slots, (flattenStationarity n b (indexedGradientRow f g rows (some i))) ^ 2 := by
  let F := flattenStationarity (K := K) n b
  let A := paddedGradientGram f g rows
  have hDet := RingHom.map_det F A
  change F A.det = (A.map F).det at hDet
  rw [show A.map F = flatStationarityGram f g rows from map_paddedGradientGram f g rows] at hDet
  rw [paddedStationarityPolynomial, map_add, activeRowSquares_eq_rowBank f g, map_sum]
  simp only [map_pow]
  exact congrArg (fun z => z + ∑ i : Fin slots, (F (indexedGradientRow f g rows (some i))) ^ 2) hDet

end PolynomialSystems
