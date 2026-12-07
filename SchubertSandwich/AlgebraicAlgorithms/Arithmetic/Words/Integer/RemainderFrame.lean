import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.PaddedRemainderEntry
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.DeterminantCircuit
import Mathlib.Data.Rat.Cast.CharZero

/-! # Integer coefficient and Cramer frames for the monic remainder test -/

namespace PolynomialSystems

open Polynomial Matrix
open scoped Polynomial

/-- The padded addresses use the two original degree fields, with a trailing
identity after the last Sylvester row. -/
def integerRemainderEntry (P Q : ℤ[X]) (pDegree qDegree degree i j : ℕ) : ℤ :=
  let qCount := qDegree - degree
  let count := qCount + (pDegree - degree)
  if i < count then
    if j < count then
      if j < qCount then
        if j ≤ degree + i then P.coeff (degree + i - j) else 0
      else
        let col := j - qCount
        if col ≤ degree + i then Q.coeff (degree + i - col) else 0
    else 0
  else if j < count then 0 else if i = j then 1 else 0

/-- The detector frame includes the correct degree metadata and the original
coefficient words. -/
def integerRemainderFrame (P Q : ℤ[X]) (degree width : ℕ) : Matrix (Fin width) (Fin width) ℤ :=
  fun i j => integerRemainderEntry P Q P.natDegree Q.natDegree degree i.val j.val

private theorem natDegree_rationalCast (p : ℤ[X]) :
    (p.map (Int.castRingHom ℚ)).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective Int.cast_injective p

/-- The frame is the image of the same Sylvester matrix over the fraction field. -/
theorem integerRemainderFrame_ratMap (P Q : ℤ[X]) (degree width : ℕ)
    (h : remainderCoefficientCount (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      degree ≤ width) :
    (integerRemainderFrame P Q degree width).map (Int.castRingHom ℚ) =
      PolynomialSystems.MatrixPadding.identityPad h
        (remainderSylvesterMatrix (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
          degree) := by
  apply Matrix.ext
  intro i j
  rw [remainderSylvesterMatrix_pad_entry]
  simp only [Matrix.map_apply]
  dsimp only [integerRemainderFrame, integerRemainderEntry, remainderCoefficientCount]
  simp only [natDegree_rationalCast, coeff_map, Fin.ext_iff]
  split_ifs <;> rfl

/-- The integer determinant is the numerator of the exact monic-solution test. -/
theorem integerRemainderFrame_det (P Q : ℤ[X]) (degree width : ℕ)
    (h : remainderCoefficientCount (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      degree ≤ width) :
    ((integerRemainderFrame P Q degree width).det : ℚ) =
      (remainderSylvesterMatrix (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
        degree).det := by
  change (Int.castRingHom ℚ) (integerRemainderFrame P Q degree width).det = _
  rw [RingHom.map_det]
  change ((integerRemainderFrame P Q degree width).map (Int.castRingHom ℚ)).det = _
  rw [integerRemainderFrame_ratMap P Q degree width h,
    PolynomialSystems.MatrixPadding.det_identityPad]

/-- When the rational determinant is nonzero, the integer determinant is nonzero. -/
theorem integerRemainderFrame_det_ne_zero_iff (P Q : ℤ[X]) (degree width : ℕ)
    (h : remainderCoefficientCount (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
      degree ≤ width) :
    (integerRemainderFrame P Q degree width).det ≠ 0 ↔
      (remainderSylvesterMatrix (P.map (Int.castRingHom ℚ)) (Q.map (Int.castRingHom ℚ))
        degree).det ≠ 0 := by
  rw [← integerRemainderFrame_det P Q degree width h]
  exact (Int.cast_ne_zero).symm

/-- Shifted integer coefficient lookups and the identity rows share the input bound. -/
theorem integerRemainderFrame_entry_bound {P Q : ℤ[X]} (degree width b : ℕ)
    (hP : ∀ j, |P.coeff j| ≤ (2 : ℤ) ^ b) (hQ : ∀ j, |Q.coeff j| ≤ (2 : ℤ) ^ b)
    (i j : Fin width) : |integerRemainderFrame P Q degree width i j| ≤ (2 : ℤ) ^ b := by
  have hbase : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by decide)
  dsimp only [integerRemainderFrame, integerRemainderEntry]
  split_ifs <;> first
  | exact hP _
  | exact hQ _
  | simpa only [abs_one] using hbase
  | simp only [abs_zero]; positivity

end PolynomialSystems
