import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.TarskiSteps
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Variation

/-! # A signed real root query through polynomial coefficient tests -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

namespace SymbolicSturmRow

variable {R : Type*} [CommRing R]

/-- The degree scans determine the input and quotient tags in each preprocessing stage. -/
structure TarskiTags where
  /-- The degree of the input polynomial whose roots are counted. -/
  rootDegree : ℕ
  /-- The degree of the derivative of the input polynomial. -/
  derivativeDegree : ℕ
  /-- The degree of the gcd of the input polynomial and its derivative. -/
  repeatedDegree : ℕ
  /-- The degree of the squarefree part of the input polynomial. -/
  squarefreeDegree : ℕ
  /-- The degree of the polynomial whose signs are queried. -/
  testDegree : ℕ
  /-- The degree of the gcd of the squarefree part and the test polynomial. -/
  commonDegree : ℕ
  /-- The degree of the retained polynomial after removing test zeros. -/
  firstDegree : ℕ
  /-- The degree of the derivative of the retained polynomial times the test. -/
  dividendDegree : ℕ
  /-- Whether the derivative times the test is the zero polynomial. -/
  dividendZero : Bool

/-- The first row has only simple roots where the test is nonzero. -/
noncomputable def tarskiFirst (a b : SymbolicSturmRow R) (d : TarskiTags) : SymbolicSturmRow R :=
  let sf := a.squarefree d.rootDegree d.derivativeDegree d.repeatedDegree
  sf.removeCommon b d.squarefreeDegree d.testDegree d.commonDegree

/-- The second row is the residue of the derivative times the test. -/
noncomputable def tarskiSecond (a b : SymbolicSturmRow R) (d : TarskiTags) : SymbolicSturmRow R :=
  (a.tarskiFirst b d).reduceTest b d.dividendDegree d.firstDegree d.dividendZero

/-- The tags computed by the successive scans agree with the specialized exact degrees. -/
noncomputable def tarskiTags (p g : ℝ[X]) : TarskiTags :=
  let sf := determinantSquarefreePart p
  let a := determinantNonzeroTestPart sf g
  let d := a.derivative * g
  ⟨p.natDegree, p.derivative.natDegree, (EuclideanDomain.gcd p p.derivative).natDegree,
    sf.natDegree, g.natDegree, (EuclideanDomain.gcd sf g).natDegree,
    a.natDegree, d.natDegree, decide (d = 0)⟩

private theorem tarskiSecond_eq_reduce (a b : SymbolicSturmRow R) (p g : ℝ[X]) :
    let q := determinantNonzeroTestPart (determinantSquarefreePart p) g
    let d := q.derivative * g
    a.tarskiSecond b (tarskiTags p g) =
      (a.tarskiFirst b (tarskiTags p g)).reduceTest b d.natDegree q.natDegree (decide (d = 0)) :=
  rfl

private theorem associated_commonQuotient {p g : ℝ[X]} (hp : p ≠ 0) (hgp : g ∣ p) :
    Associated (p / g) (p / normalize g) := by
  have hg : g ≠ 0 := fun hz => hp (zero_dvd_iff.mp (hz ▸ hgp))
  have hn := (monic_normalize hg).ne_zero
  have h₁ := EuclideanDomain.mul_div_cancel' hg hgp
  have h₂ := EuclideanDomain.mul_div_cancel' hn ((normalize_associated g).dvd.trans hgp)
  apply Associated.of_mul_left ?_ (associated_normalize g) hg
  rw [h₁, h₂]
  exact Associated.refl _

private theorem determinantSquarefreePart_separable {p : ℝ[X]} (hp : p ≠ 0) :
    (determinantSquarefreePart p).Separable := by
  have h := associated_commonQuotient hp (EuclideanDomain.gcd_dvd_left p p.derivative)
  rw [determinantSquarefreePart_eq hp, neffSquarefreePart]
  exact h.separable (separable_squarefreeQueryPolynomial hp)

private theorem determinantNonzeroTestPart_coprime {p g : ℝ[X]} (hp : p.Separable) :
    (determinantNonzeroTestPart p g).Separable ∧ IsCoprime (determinantNonzeroTestPart p g) g := by
  let d := EuclideanDomain.gcd p g
  have hdiv : d ∣ p := EuclideanDomain.gcd_dvd_left p g
  have hd : d ≠ 0 := fun hz => hp.ne_zero (zero_dvd_iff.mp (hz ▸ hdiv))
  have hnorm : normalize d ∣ p := (normalize_associated d).dvd.trans hdiv
  have h := associated_commonQuotient hp.ne_zero hdiv
  rw [determinantNonzeroTestPart, determinantPolynomialGcdInitial_eq,
    determinantPolynomialQuotient_eq hp.ne_zero (monic_normalize hd).ne_zero
      (natDegree_le_of_dvd hnorm hp.ne_zero)]
  obtain ⟨hS, hC, _⟩ := nonzeroTestPolynomial_spec (g := g) hp
  exact ⟨h.separable hS, hC.of_isCoprime_of_dvd_left h.dvd'⟩

private theorem specialize_nonzeroTest_at (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (p g : ℝ[X]) (hA : a.specialize f = p) (hB : b.specialize f = g)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : p ≠ 0) :
    let d := EuclideanDomain.gcd p g
    let r := a.removeCommon b p.natDegree g.natDegree d.natDegree
    f r.denominator ≠ 0 ∧ r.specialize f = determinantNonzeroTestPart p g := by
  subst p
  subst g
  exact specialize_nonzeroTest f a b ha hb hp

private theorem specialize_reduceTest_at (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (p g : ℝ[X]) (hA : a.specialize f = p) (hB : b.specialize f = g)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : p ≠ 0) :
    let d := p.derivative * g
    let r := a.reduceTest b d.natDegree p.natDegree (decide (d = 0))
    f r.denominator ≠ 0 ∧ r.specialize f = determinantPolynomialRemainder d p := by
  subst p
  subst g
  exact specialize_reduceTest f a b ha hb hp

/-- The specialized first Tarski row has nonzero denominator and is the part of the squarefree input
on which the test is nonzero. -/
theorem tarskiFirst_spec (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0) :
    let p := a.specialize f
    let g := b.specialize f
    let left := a.tarskiFirst b (tarskiTags p g)
    f left.denominator ≠ 0 ∧
      left.specialize f = determinantNonzeroTestPart (determinantSquarefreePart p) g := by
  intro p g left
  let s := determinantSquarefreePart p
  let sf := a.squarefree p.natDegree p.derivative.natDegree (EuclideanDomain.gcd p
    p.derivative).natDegree
  have hS := specialize_squarefree f a ha hp
  change f sf.denominator ≠ 0 ∧ sf.specialize f = s at hS
  have hs : s.Separable := determinantSquarefreePart_separable hp
  exact specialize_nonzeroTest_at f sf b s g hS.2 rfl hS.1 hb hs.ne_zero

/-- The specialized second Tarski row has nonzero denominator and is the remainder of the first
row's derivative times the test modulo the first row. -/
theorem tarskiSecond_spec (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0) :
    let p := a.specialize f
    let g := b.specialize f
    let q := determinantNonzeroTestPart (determinantSquarefreePart p) g
    let right := a.tarskiSecond b (tarskiTags p g)
    f right.denominator ≠ 0 ∧
      right.specialize f = determinantPolynomialRemainder (q.derivative * g) q := by
  intro p g q
  let left := a.tarskiFirst b (tarskiTags p g)
  have hL : f left.denominator ≠ 0 ∧ left.specialize f = q := tarskiFirst_spec f a b ha hb hp
  have hs := determinantSquarefreePart_separable hp
  have hNZ : q ≠ 0 := (determinantNonzeroTestPart_coprime (g := g) hs).1.ne_zero
  change f (a.tarskiSecond b (tarskiTags p g)).denominator ≠ 0 ∧
    (a.tarskiSecond b (tarskiTags p g)).specialize f = determinantPolynomialRemainder
      (q.derivative * g) q
  rw [tarskiSecond_eq_reduce a b p g]
  exact specialize_reduceTest_at f left b q g hL.2 rfl hL.1 hb hNZ

private theorem determinantRealQuery_at (p g : ℝ[X]) (hp : p ≠ 0) :
    let q := determinantNonzeroTestPart (determinantSquarefreePart p) g
    determinantEndpointQuery evaluationSign q (q.derivative * g % q) = determinantRealQuery
      p g := by
  intro q
  rw [determinantRealQuery, ite_eq_right hp]
  change _ = determinantEndpointQuery evaluationSign q (determinantPolynomialRemainder
    (q.derivative * g) q)
  rw [determinantPolynomialRemainder_eq]

/-- The variations of evaluated polynomial endpoint tests give the signed root
sum. The zero first polynomial is the separate zero-query branch. -/
theorem tarskiEndpointDifference_spec (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0) :
    let p := a.specialize f
    let g := b.specialize f
    let left := a.tarskiFirst b (tarskiTags p g)
    let right := a.tarskiSecond b (tarskiTags p g)
    let q := left.specialize f
    let r := right.specialize f
    endpointDifference (evaluationSign ∘ f) left right q.natDegree r.natDegree
      (sturmDegreeList q r) (decide (r = 0)) = determinantRealQuery p g := by
  intro p g left right q r
  let expected := determinantNonzeroTestPart (determinantSquarefreePart p) g
  have hL : f left.denominator ≠ 0 ∧ q = expected := tarskiFirst_spec f a b ha hb hp
  have hS : f right.denominator ≠ 0 ∧
      r = determinantPolynomialRemainder (expected.derivative * g) expected :=
    tarskiSecond_spec f a b ha hb hp
  obtain ⟨hQ, heQ⟩ := hL
  obtain ⟨hR, heR⟩ := hS
  obtain ⟨hs, hcop⟩ := determinantNonzeroTestPart_coprime (g := g)
    (determinantSquarefreePart_separable hp)
  change expected.Separable at hs
  change IsCoprime expected g at hcop
  rw [← heQ] at hs hcop
  rw [← heQ, determinantPolynomialRemainder_eq] at heR
  have hdeg (hr : r ≠ 0) : r.natDegree < q.natDegree := by
    rw [heR] at hr ⊢
    exact natDegree_lt_natDegree hr (degree_mod_lt _ hs.ne_zero)
  have hcr : IsCoprime q r := by
    have hinit : IsCoprime (-(q.derivative * g)) q :=
      (IsCoprime.neg_left_iff _ _).mpr (IsCoprime.mul_right hs hcop).symm
    rw [heR]
    simpa only [neg_neg] using isCoprime_sturm_step hinit
  rw [endpointDifference_spec f left right hQ hR hs.ne_zero hdeg hcr]
  change determinantEndpointQuery evaluationSign q r = determinantRealQuery p g
  rw [heR, heQ]
  exact determinantRealQuery_at p g hp

end SymbolicSturmRow

end PolynomialSystems
