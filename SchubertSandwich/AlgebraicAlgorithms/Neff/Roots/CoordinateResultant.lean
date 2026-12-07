
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.CoordinateEquations
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.PaddedResultant

/-! # The two coordinate projections of a complex root -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial ComplexConjugate

/-- The Sylvester determinant for the indicated retained coordinate. -/
noncomputable def rootCoordinateResultant (p : ℤ[X]) (n : ℕ) (coord : RootCoordinate) : ℤ[X] :=
  (rootCoordinateEquation p n coord false).resultant (rootCoordinateEquation p n coord true) n n

private theorem coordinateCommonRoot_iff (p : ℤ[X]) (n : ℕ) (hdeg : p.natDegree ≤ n)
    (coord : RootCoordinate) (a b : ℂ) :
    (specializeCoordinate a (rootCoordinateEquation p n coord false)).eval b = 0 ∧
      (specializeCoordinate a (rootCoordinateEquation p n coord true)).eval b = 0 ↔
    p.eval₂ (Int.castRingHom ℂ)
        ((coord.coordinates a b).1 + Complex.I * (coord.coordinates a b).2) = 0 ∧
      p.eval₂ (Int.castRingHom ℂ)
        ((coord.coordinates a b).1 - Complex.I * (coord.coordinates a b).2) = 0 := by
  have hp := rootCoordinateEquation_combine p n hdeg coord a b false
  have hm := rootCoordinateEquation_combine p n hdeg coord a b true
  dsimp only at hp hm
  simp only [Bool.false_eq_true, ↓reduceIte] at hp
  simp only [ite_true, neg_mul] at hm
  simp only [sub_eq_add_neg]
  rw [← hp, ← hm]
  constructor
  · rintro ⟨hp, hm⟩
    simp [hp, hm]
  · rintro ⟨hp, hm⟩
    constructor
    · linear_combination (hp + hm) / 2
    · apply (mul_eq_zero.mp _).resolve_right Complex.I_ne_zero
      linear_combination (hp - hm) / 2

/-- The determinant vanishes precisely when the two coordinate equations share a complex root. -/
theorem rootCoordinateResultant_eval_eq_zero_iff (p : ℤ[X]) (n : ℕ) (hn : 0 < n)
    (hdeg : p.natDegree ≤ n) (hlead : p.coeff n ≠ 0) (coord : RootCoordinate) (a : ℂ) :
    (rootCoordinateResultant p n coord).eval₂ (Int.castRingHom ℂ) a = 0 ↔
      ∃ b, p.eval₂ (Int.castRingHom ℂ)
          ((coord.coordinates a b).1 + Complex.I * (coord.coordinates a b).2) = 0 ∧
        p.eval₂ (Int.castRingHom ℂ)
          ((coord.coordinates a b).1 - Complex.I * (coord.coordinates a b).2) = 0 := by
  change (eval₂RingHom (Int.castRingHom ℂ) a) ((rootCoordinateEquation p n coord false).resultant
    (rootCoordinateEquation p n coord true) n n) = 0 ↔ _
  rw [← resultant_map_map]
  exact (paddedResultant_eq_zero_iff_commonRoot hn
    (specializeCoordinate_natDegree_le p n coord false a)
    (specializeCoordinate_natDegree_le p n coord true a)
    (specializeCoordinate_fullDegree p n hlead coord a)).trans
      (exists_congr fun b => coordinateCommonRoot_iff p n hdeg coord a b)

private theorem eval₂_conj_int (p : ℤ[X]) (z : ℂ) :
    p.eval₂ (Int.castRingHom ℂ) (conj z) = conj (p.eval₂ (Int.castRingHom ℂ) z) := by
  simp only [eval₂_eq_sum_range, Int.coe_castRingHom, map_sum, map_mul, map_pow, map_intCast]

/-- Every complex root contributes its real coordinate to the first elimination polynomial. -/
theorem rootCoordinateResultant_eval_re (p : ℤ[X]) (n : ℕ) (hn : 0 < n)
    (hdeg : p.natDegree ≤ n) (hlead : p.coeff n ≠ 0) (z : ℂ)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0) :
    (rootCoordinateResultant p n .real).eval₂ (Int.castRingHom ℂ) (z.re : ℂ) = 0 := by
  refine (rootCoordinateResultant_eval_eq_zero_iff p n hn hdeg hlead .real _).mpr ⟨z.im, ?_, ?_⟩
  · simpa only [RootCoordinate.coordinates, mul_comm Complex.I, Complex.re_add_im] using hz
  · have heq : (z.re : ℂ) - Complex.I * (z.im : ℂ) = conj z := by
      simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        sub_eq_add_neg, mul_comm Complex.I] using congrArg (starRingEnd ℂ) (Complex.re_add_im z)
    simp only [RootCoordinate.coordinates, heq, eval₂_conj_int, hz, map_zero]

/-- Every complex root contributes its imaginary coordinate to the second elimination polynomial. -/
theorem rootCoordinateResultant_eval_im (p : ℤ[X]) (n : ℕ) (hn : 0 < n)
    (hdeg : p.natDegree ≤ n) (hlead : p.coeff n ≠ 0) (z : ℂ)
    (hz : p.eval₂ (Int.castRingHom ℂ) z = 0) :
    (rootCoordinateResultant p n .imag).eval₂ (Int.castRingHom ℂ) (z.im : ℂ) = 0 := by
  refine (rootCoordinateResultant_eval_eq_zero_iff p n hn hdeg hlead .imag _).mpr ⟨z.re, ?_, ?_⟩
  · simpa only [RootCoordinate.coordinates, mul_comm Complex.I, Complex.re_add_im] using hz
  · have heq : (z.re : ℂ) - Complex.I * (z.im : ℂ) = conj z := by
      simpa only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
        sub_eq_add_neg, mul_comm Complex.I] using congrArg (starRingEnd ℂ) (Complex.re_add_im z)
    simp only [RootCoordinate.coordinates, heq, eval₂_conj_int, hz, map_zero]

private noncomputable def coordinateFromPair (coord : RootCoordinate) (zw : ℂ × ℂ) : ℂ :=
  match coord with
  | .real => (zw.1 + zw.2) / 2
  | .imag => (zw.1 - zw.2) / (2 * Complex.I)

private theorem coordinateFromPair_values (coord : RootCoordinate) (a b : ℂ) :
    let x := (coord.coordinates a b).1
    let y := (coord.coordinates a b).2
    coordinateFromPair coord (x + Complex.I * y, x - Complex.I * y) = a := by
  cases coord <;> dsimp [coordinateFromPair, RootCoordinate.coordinates] <;>
    field_simp [Complex.I_ne_zero] <;> ring

/-- The two elimination polynomials are nonzero because their complex roots project from a finite
set of pairs of roots of the source polynomial. -/
theorem rootCoordinateResultant_ne_zero (p : ℤ[X]) (n : ℕ) (hn : 0 < n)
    (hdeg : p.natDegree ≤ n) (hlead : p.coeff n ≠ 0) (coord : RootCoordinate) :
    rootCoordinateResultant p n coord ≠ 0 := by
  have hp : p ≠ 0 := by
    rintro rfl
    exact hlead (coeff_zero _)
  have hmap : p.map (Int.castRingHom ℂ) ≠ 0 :=
    (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp
  let Z : Set ℂ := {z | p.eval₂ (Int.castRingHom ℂ) z = 0}
  have hZ : Z.Finite := by
    simpa only [Z, IsRoot, eval_map] using finite_setOfPred_isRoot hmap
  have hfin := (hZ.prod hZ).image (coordinateFromPair coord)
  by_contra hzero
  have hs : Set.univ ⊆ coordinateFromPair coord '' (Z ×ˢ Z) := by
    intro a _
    have ha : (rootCoordinateResultant p n coord).eval₂ (Int.castRingHom ℂ) a = 0 := by
      rw [hzero, eval₂_zero]
    obtain ⟨b, hz, hw⟩ := (rootCoordinateResultant_eval_eq_zero_iff p n hn hdeg hlead coord a).mp ha
    let pair := ((coord.coordinates a b).1 + Complex.I * (coord.coordinates a b).2,
      (coord.coordinates a b).1 - Complex.I * (coord.coordinates a b).2)
    refine ⟨pair, ?_, coordinateFromPair_values coord a b⟩
    exact Set.mem_prod.mpr ⟨hz, hw⟩
  exact Set.infinite_univ (hfin.subset hs)

end PolynomialSystems
