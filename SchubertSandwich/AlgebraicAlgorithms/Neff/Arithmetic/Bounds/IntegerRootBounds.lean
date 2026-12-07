import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.RootSeparation
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.RootEnumeration
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.RootBounds

/-! # Dyadic radius and separation from integral coefficient bounds -/

namespace PolynomialSystems

open Complex Polynomial
open scoped Polynomial

/-- The integer resultant yields a polynomial separation exponent. -/
def integerRootSeparationBits (degree coefficientBits : ℕ) : ℕ :=
  coefficientBits * degree + (coefficientBits + (coefficientBits + 2) * degree) * degree

/-- Every root lies within the dyadic radius given by the coefficient width. -/
theorem integerPolynomial_rootRadius {p : ℤ[X]} (hp : p ≠ 0) {coefficientBits : ℕ}
    (hcoeff : ∀ i, |(p.coeff i : ℝ)| ≤ (2 : ℝ) ^ coefficientBits) {z : ℂ}
    (hz : (p.map (Int.castRingHom ℂ)).IsRoot z) :
    ‖z‖ ≤ (2 : ℝ) ^ (coefficientBits + 1) := by
  let P := p.map (Int.castRingHom ℂ)
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hd : P.natDegree = p.natDegree := natDegree_map_eq_of_injective hi p
  have hlead : 1 ≤ ‖P.coeff P.natDegree‖ := by
    change 1 ≤ ‖(p.map (Int.castRingHom ℂ)).coeff P.natDegree‖
    rw [hd, coeff_map]
    change 1 ≤ ‖(p.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs]
    have h := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp))
    exact_mod_cast h
  have h := RelativizedClasses.root_norm_le_one_add hz hlead (fun i _ => by
    rw [coeff_map]
    exact (Complex.norm_intCast _).trans_le (hcoeff i))
  rw [pow_succ]
  have hone : 1 ≤ (2 : ℝ) ^ coefficientBits := one_le_pow₀ (by norm_num)
  linarith

/-- Distinct roots of a squarefree integer polynomial are separated by the
computed reciprocal power of two. -/
theorem integerPolynomial_rootSeparation {p : ℤ[X]} (hp : p ≠ 0) {coefficientBits : ℕ}
    (hcoeff : ∀ i, |(p.coeff i : ℝ)| ≤ (2 : ℝ) ^ coefficientBits)
    (hsep : (p.map (Int.castRingHom ℂ)).Separable) {z w : ℂ}
    (hz : (p.map (Int.castRingHom ℂ)).IsRoot z) (hw : (p.map (Int.castRingHom ℂ)).IsRoot w)
    (hne : z ≠ w) :
    (1 / 2 : ℝ) ^ integerRootSeparationBits p.natDegree coefficientBits ≤ ‖z - w‖ := by
  let P := p.map (Int.castRingHom ℂ)
  let roots := complexRootEnumeration P
  let n := p.natDegree
  let L := (2 : ℝ) ^ coefficientBits
  let R := (2 : ℝ) ^ (coefficientBits + 1)
  let D := (2 : ℝ) ^ (coefficientBits + 2)
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff hi).mpr hp
  have hd : P.natDegree = n := natDegree_map_eq_of_injective hi p
  have hdim : P.natDegree = Fintype.card (Fin P.natDegree) := (Fintype.card_fin _).symm
  have hlead : ‖P.leadingCoeff‖ ≤ L := by
    change ‖(p.map (Int.castRingHom ℂ)).leadingCoeff‖ ≤ _
    rw [leadingCoeff_map_of_injective hi]
    exact (Complex.norm_intCast _).trans_le (hcoeff p.natDegree)
  have hRD : 2 * R ≤ D := by
    dsimp [R, D]
    rw [show coefficientBits + 2 = coefficientBits + 1 + 1 by omega, pow_succ]
    exact (mul_comm _ _).le
  obtain ⟨i, ri⟩ := exists_complexRootEnumeration_eq hP hz
  obtain ⟨j, rj⟩ := exists_complexRootEnumeration_eq hP hw
  have hij : i ≠ j := fun h => hne (ri.symm.trans (h ▸ rj))
  have hL : 1 ≤ L := by
    dsimp [L]
    exact one_le_pow₀ (by norm_num)
  have hD : 1 ≤ D := by
    dsimp [D]
    exact one_le_pow₀ (by norm_num)
  have hb := integerPolynomial_rootDistance_lower p roots P.leadingCoeff hdim
    (complexRootEnumeration_factor_general P) hsep R L D hlead hL hD hRD
      (fun i => integerPolynomial_rootRadius hp hcoeff (complexRootEnumeration_isRoot hP i)) i j hij
  rw [Fintype.card_fin, hd, (show roots i = z from ri), (show roots j = w from rj)] at hb
  have he : L ^ n * (L * D ^ n) ^ n = (2 : ℝ) ^ integerRootSeparationBits n coefficientBits := by
    unfold integerRootSeparationBits
    dsimp only [L, D]
    simp only [← pow_mul, ← pow_add]
  rw [he] at hb
  simpa only [div_pow, one_pow] using hb

end PolynomialSystems
