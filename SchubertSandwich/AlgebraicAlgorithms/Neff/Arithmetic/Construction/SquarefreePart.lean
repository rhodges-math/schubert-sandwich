
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.EuclideanDomain.Basic

/-! # Removing repeated roots before the splitting recursion -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial Classical

/-- The quotient by the greatest common divisor with the derivative. -/
noncomputable def neffSquarefreePart {K : Type*} [Field K] [DecidableEq K] (p : K[X]) : K[X] :=
  p / normalize (EuclideanDomain.gcd p p.derivative)

private theorem pow_X_sub_C_dvd_map_gcd {K L : Type*} [Field K] [Field L] [DecidableEq K]
    (f : K →+* L) (p q : K[X]) (r : L) (k : ℕ) :
    (X - C r) ^ k ∣ (EuclideanDomain.gcd p q).map f ↔
      (X - C r) ^ k ∣ p.map f ∧ (X - C r) ^ k ∣ q.map f := by
  constructor
  · intro h
    exact ⟨h.trans (Polynomial.map_dvd f (EuclideanDomain.gcd_dvd_left p q)),
      h.trans (Polynomial.map_dvd f (EuclideanDomain.gcd_dvd_right p q))⟩
  · rintro ⟨hp, hq⟩
    rw [EuclideanDomain.gcd_eq_gcd_ab, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul]
    exact dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_left hq _)

/-- Over every extension field of characteristic zero, the quotient keeps each
root and changes its multiplicity to one. -/
theorem neffSquarefreePart_rootMultiplicity_map {K L : Type*} [Field K] [Field L] [CharZero L]
    [DecidableEq K] (f : K →+* L) {p : K[X]} (hp : p ≠ 0) (r : L) :
    ((neffSquarefreePart p).map f).rootMultiplicity r =
      if (p.map f).IsRoot r then 1 else 0 := by
  classical
  let d := EuclideanDomain.gcd p p.derivative
  let g := normalize d
  let G := g.map f
  let P := p.map f
  let Q := (neffSquarefreePart p).map f
  have hd : d ≠ 0 := by
    intro h
    exact hp (zero_dvd_iff.mp (h ▸ EuclideanDomain.gcd_dvd_left p p.derivative))
  have hg : g ≠ 0 := (monic_normalize hd).ne_zero
  have hgd : g ∣ d := (normalize_associated d).dvd
  have hdg : d ∣ g := (associated_normalize d).dvd
  have hG : G ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr hg
  have hP : P ≠ 0 := (Polynomial.map_ne_zero_iff f.injective).mpr hp
  have hprod : G * Q = P := by
    rw [← Polynomial.map_mul]
    congr 1
    exact EuclideanDomain.mul_div_cancel' hg (hgd.trans (EuclideanDomain.gcd_dvd_left p
      p.derivative))
  have hQ : Q ≠ 0 := fun h => hP (hprod.symm.trans (by rw [h, mul_zero]))
  change Q.rootMultiplicity r = if P.IsRoot r then 1 else 0
  split_ifs with hr
  · have hder : P.derivative ≠ 0 := by
      intro h
      have hc := eq_C_of_derivative_eq_zero h
      have hl : P.coeff 0 ≠ 0 := by
        intro he
        exact hP (by rw [hc, he, map_zero])
      exact not_isRoot_C (P.coeff 0) r hl (hc ▸ hr)
    have hmult (k : ℕ) : k ≤ G.rootMultiplicity r ↔
        k ≤ P.rootMultiplicity r ∧ k ≤ P.derivative.rootMultiplicity r := by
      rw [le_rootMultiplicity_iff hG, le_rootMultiplicity_iff hP, le_rootMultiplicity_iff hder]
      change _ ↔ _ ∧ _ ∣ (p.map f).derivative
      rw [derivative_map]
      trans (X - C r) ^ k ∣ d.map f
      · exact ⟨fun h => h.trans (Polynomial.map_dvd f hgd),
          fun h => h.trans (Polynomial.map_dvd f hdg)⟩
      · exact pow_X_sub_C_dvd_map_gcd f p p.derivative r k
    have hderiv := derivative_rootMultiplicity_of_root hr
    have hmin : G.rootMultiplicity r = P.rootMultiplicity r - 1 := by
      have h₁ := (hmult _).mp le_rfl
      have h₂ := (hmult (P.rootMultiplicity r - 1)).mpr ⟨Nat.sub_le _ _, by rw [hderiv]⟩
      omega
    have ht := congrArg (rootMultiplicity r) hprod
    rw [rootMultiplicity_mul (mul_ne_zero hG hQ), hmin] at ht
    have hpos := (rootMultiplicity_pos hP).mpr hr
    omega
  · apply rootMultiplicity_eq_zero
    intro he
    apply hr
    rw [← hprod]
    change (G * Q).eval r = 0
    rw [eval_mul, show Q.eval r = 0 from he, mul_zero]

end PolynomialSystems
