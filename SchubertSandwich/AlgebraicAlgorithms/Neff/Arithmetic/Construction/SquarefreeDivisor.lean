import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.MultiplicityLayers
import Mathlib.FieldTheory.Separable

/-! # Squarefree layer divisors and their monic normalizations -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [CharZero K] [DecidableEq K]

/-- The determinant squarefree part divides the original polynomial. -/
theorem determinantSquarefreePart_dvd {p : K[X]} (hp : p ≠ 0) :
    determinantSquarefreePart p ∣ p := by
  rw [determinantSquarefreePart_eq hp]
  unfold neffSquarefreePart
  let g := normalize (EuclideanDomain.gcd p p.derivative)
  have hg : g ∣ p := (normalize_dvd_iff).mpr (EuclideanDomain.gcd_dvd_left _ _)
  have hn : g ≠ 0 := fun h => hp (zero_dvd_iff.mp (h ▸ hg))
  exact ⟨g, by rw [mul_comm, EuclideanDomain.mul_div_cancel' hn hg]⟩

/-- Each squarefree layer divides the input. -/
theorem derivativePrefixLayer_dvd {p : K[X]} (hp : p ≠ 0) (k : ℕ) :
    derivativePrefixLayer p k ∣ p := by
  have hd := derivativePrefixFactor_dvd p k
  have hf : derivativePrefixFactor p k ≠ 0 := fun h => hp (zero_dvd_iff.mp (h ▸ hd))
  exact (determinantSquarefreePart_dvd hf).trans hd

/-- Each normalized layer is monic and keeps the same multiset of roots. -/
theorem derivativePrefixLayer_normalize_spec {L : Type*} [Field L] [DecidableEq L]
    (f : K →+* L) {p : K[X]} (hp : p ≠ 0) (k : ℕ) :
    let q := derivativePrefixLayer p k
    (normalize q).Monic ∧ normalize q ∣ p ∧
      ((normalize q).map f).roots = (q.map f).roots := by
  let q := derivativePrefixLayer p k
  have hdiv := derivativePrefixLayer_dvd hp k
  have hq : q ≠ 0 := fun h => hp (zero_dvd_iff.mp (h ▸ hdiv))
  exact ⟨monic_normalize hq, normalize_dvd_iff.mpr hdiv, by rw [Polynomial.map_normalize,
    roots_normalize]⟩

end PolynomialSystems
