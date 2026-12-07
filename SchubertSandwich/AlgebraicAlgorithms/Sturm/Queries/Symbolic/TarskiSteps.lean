import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Gcd
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Fractions
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.DeterminantTarskiQuery

/-! # Fraction-free preprocessing for determinant Tarski queries -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

namespace SymbolicSturmRow

variable {R : Type*} [CommRing R]

/-- Divide by the normalized common factor found by the least nonzero determinant. -/
noncomputable def removeCommon (a b : SymbolicSturmRow R) (m n j : ℕ) : SymbolicSturmRow R :=
  a.quotient (a.normalizedAt b m n j) m j

/-- At the true degree tags, removing the common factor specializes to division by the normalized
gcd with nonzero denominator. -/
theorem specialize_removeCommon (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0) :
    let p := a.specialize f
    let q := b.specialize f
    let g := EuclideanDomain.gcd p q
    let r := a.removeCommon b p.natDegree q.natDegree g.natDegree
    f r.denominator ≠ 0 ∧ r.specialize f = p / normalize g := by
  intro p q g r
  let d := a.normalizedAt b p.natDegree q.natDegree g.natDegree
  have h := specialize_commonFactor f a b ha hb hp
  change _ ∧ _ ∧ f d.denominator ≠ 0 ∧ d.specialize f = normalize g at h
  obtain ⟨_, _, hd, he⟩ := h
  have hdiv : g ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hg : g ≠ 0 := fun hz => hp (zero_dvd_iff.mp (hz ▸ hdiv))
  have hd0 : d.specialize f ≠ 0 := by
    rw [he]
    exact (monic_normalize hg).ne_zero
  have htag : (d.specialize f).natDegree = g.natDegree := by rw [he, natDegree_normalize]
  have hD : (d.specialize f).natDegree ≤ (a.specialize f).natDegree :=
    htag.symm ▸ natDegree_le_of_dvd hdiv hp
  have hQ := specialize_quotient f a d ha hd hp hd0 hD
  dsimp only at hQ
  rw [htag, he] at hQ
  exact hQ

/-- The square-free preprocessing reuses the same common-factor operation with the derivative. -/
noncomputable def squarefree (a : SymbolicSturmRow R) (m n j : ℕ) : SymbolicSturmRow R :=
  a.removeCommon a.derivative m n j

/-- At the true degree tags, the symbolic squarefree row specializes to the determinant squarefree
part with nonzero denominator. -/
theorem specialize_squarefree (f : R →+* ℝ) (a : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hp : a.specialize f ≠ 0) :
    let p := a.specialize f
    let g := EuclideanDomain.gcd p p.derivative
    let r := a.squarefree p.natDegree p.derivative.natDegree g.natDegree
    f r.denominator ≠ 0 ∧ r.specialize f = determinantSquarefreePart p := by
  intro p g r
  have h := specialize_removeCommon f a a.derivative ha ha hp
  dsimp only at h
  rw [specialize_derivative] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [determinantSquarefreePart_eq hp, neffSquarefreePart]

/-- Removing roots common with the test again uses the same primitive. -/
theorem specialize_nonzeroTest (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0) :
    let p := a.specialize f
    let q := b.specialize f
    let g := EuclideanDomain.gcd p q
    let r := a.removeCommon b p.natDegree q.natDegree g.natDegree
    f r.denominator ≠ 0 ∧ r.specialize f = determinantNonzeroTestPart p q := by
  intro p q g r
  have h := specialize_removeCommon f a b ha hb hp
  refine ⟨h.1, h.2.trans ?_⟩
  have hg : g ≠ 0 := fun hz =>
    hp (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left p q))
  have hn : normalize g ∣ p :=
    (normalize_associated g).dvd.trans (EuclideanDomain.gcd_dvd_left p q)
  rw [determinantNonzeroTestPart, determinantPolynomialGcdInitial_eq,
    determinantPolynomialQuotient_eq hp (monic_normalize hg).ne_zero (natDegree_le_of_dvd hn hp)]

/-- The second endpoint row is the derivative times the test, reduced by the
first endpoint row. A zero dividend needs no quotient computation. -/
noncomputable def reduceTest (a b : SymbolicSturmRow R) (m n : ℕ)
    (zeroDividend : Bool) : SymbolicSturmRow R :=
  if zeroDividend then ofPolynomial 0 else (a.derivative.mul b).remainder a m n

/-- The reduced symbolic test has nonzero specialized denominator and equals the
derivative-times-test remainder modulo the first input. -/
theorem specialize_reduceTest (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0) :
    let p := a.specialize f
    let q := b.specialize f
    let d := p.derivative * q
    let r := a.reduceTest b d.natDegree p.natDegree (decide (d = 0))
    f r.denominator ≠ 0 ∧ r.specialize f = determinantPolynomialRemainder d p := by
  intro p q d r
  rw [determinantPolynomialRemainder_eq]
  by_cases hz : d = 0
  · have h : r = ofPolynomial 0 := by simp only [r, reduceTest, hz, decide_true, ite_true]
    rw [h, hz]
    exact ⟨by simp [ofPolynomial], by simp⟩
  let v := a.derivative.mul b
  have hv : f v.denominator ≠ 0 := by
    change f (a.denominator * b.denominator) ≠ 0
    rw [map_mul]
    exact mul_ne_zero ha hb
  have he : v.specialize f = d := by
    simp only [v, specialize_mul, specialize_derivative, d, p, q]
  have h0 : v.specialize f ≠ 0 := by rwa [he]
  have h := specialize_remainder f v a hv ha h0 hp
  dsimp only at h
  rw [he] at h
  simpa only [r, reduceTest, decide_eq_false hz, Bool.false_eq_true, ite_false, v] using h

end SymbolicSturmRow

end PolynomialSystems
