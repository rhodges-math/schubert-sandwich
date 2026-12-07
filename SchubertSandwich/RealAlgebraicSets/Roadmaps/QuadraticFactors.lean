import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import SchubertSandwich.RealAlgebraicSets.Roadmaps.PolynomialGerms

/-! # Degree-two factorization in the ordered germ fields

The real irreducible factor theorem passes to the ordered germ field by
choosing bounded-degree representatives of a factorization at each index.
-/

namespace RealAlgebraicSets

open Polynomial Filter

/-- Every irreducible polynomial over the field has degree at most two. -/
def HasQuadraticFactors (K : Type*) [Field K] : Prop :=
  ∀ p : Polynomial K, Irreducible p → p.natDegree ≤ 2

/-- Real polynomials factor into linear and quadratic factors over the real field. -/
theorem hasQuadraticFactors_real : HasQuadraticFactors ℝ :=
  fun _ hp => hp.natDegree_le_two

/-- A polynomial of degree greater than two has a linear or quadratic
monic factor with a nonconstant complementary factor. -/
theorem exists_small_factorization {K : Type*} [Field K] (hK : HasQuadraticFactors K)
    {p : Polynomial K} (hp : 2 < p.natDegree) :
    ∃ q r : Polynomial K, p = q * r ∧ q.Monic ∧
      (q.natDegree = 1 ∨ q.natDegree = 2) ∧ 0 < r.natDegree ∧ r.natDegree ≤ p.natDegree := by
  have hp₀ : p ≠ 0 := by rintro rfl; simp at hp
  obtain ⟨q, hmonic, hq, r, hr⟩ :=
    p.exists_monic_irreducible_factor (not_isUnit_of_natDegree_pos _ (by omega))
  have hr₀ : r ≠ 0 := by rintro rfl; simp at hr; exact hp₀ hr
  have hdegq := hK q hq
  have hposq := hq.natDegree_pos
  have hdeg : p.natDegree = q.natDegree + r.natDegree := by rw [hr, natDegree_mul hq.ne_zero hr₀]
  exact ⟨q, r, hr, hmonic, by omega, by omega, by omega⟩

/-- The degree-two irreducible factor bound holds in every ultraproduct of
a field having this bound. -/
theorem hasQuadraticFactors_germ {ι K : Type*} [Field K] (hK : HasQuadraticFactors K)
    (l : Ultrafilter ι) : HasQuadraticFactors (Germ (l : Filter ι) K) := by
  classical
  intro p hp
  by_contra hn
  have hn' : 2 < p.natDegree := Nat.lt_of_not_ge hn
  let n := p.natDegree
  obtain ⟨u, hdeg, hpu⟩ := exists_polynomialGerm l hp.ne_zero
  have hfac (i : ι) (hi : (u i).natDegree = n) :=
    exists_small_factorization hK (show 2 < (u i).natDegree from hi.symm ▸ hn')
  choose q' r' heq hmonic hqdeg hrpos hrdeg using hfac
  let q (i : ι) : Polynomial K := if h : (u i).natDegree = n then q' i h else 1
  let r (i : ι) : Polynomial K := if h : (u i).natDegree = n then r' i h else 1
  have hqeq (i : ι) (hi : (u i).natDegree = n) : q i = q' i hi := dite_eq_left hi
  have hreq (i : ι) (hi : (u i).natDegree = n) : r i = r' i hi := dite_eq_left hi
  have hq : ∀ᶠ i in l, (q i).natDegree = 1 ∨ (q i).natDegree = 2 := by
    filter_upwards [hdeg] with i hi
    have hi' : (u i).natDegree = n := hi
    rw [hqeq i hi']
    exact hqdeg i hi'
  have hqcap : ∀ᶠ i in l, (q i).natDegree ≤ 2 := hq.mono fun _ h => by omega
  have hrcap : ∀ᶠ i in l, (r i).natDegree ≤ n := by
    filter_upwards [hdeg] with i hi
    have hi' : (u i).natDegree = n := hi
    rw [hreq i hi']
    exact (hrdeg i hi').trans hi'.le
  have hprod : ∀ᶠ i in l, u i = q i * r i := by
    filter_upwards [hdeg] with i hi
    have hi' : (u i).natDegree = n := hi
    rw [hqeq i hi', hreq i hi']
    exact heq i hi'
  have hq0 : ∀ᶠ i in l, q i ≠ 0 := hq.mono fun i hi => by
    intro hz
    simp [hz] at hi
  have hr0 : ∀ᶠ i in l, r i ≠ 0 := by
    filter_upwards [hdeg] with i hi
    have hi' : (u i).natDegree = n := hi
    have hc : 0 < (r i).natDegree := by
      rw [hreq i hi']
      exact hrpos i hi'
    rintro hz
    simp [hz] at hc
  have hqConst : ∃ k, (k = 1 ∨ k = 2) ∧ ∀ᶠ i in l, (q i).natDegree = k := by
    rcases Ultrafilter.eventually_or.mp hq with h | h
    · exact ⟨1, .inl rfl, h⟩
    · exact ⟨2, .inr rfl, h⟩
  obtain ⟨k, hk, hqk⟩ := hqConst
  have hrk : ∀ᶠ i in l, (r i).natDegree = n - k := by
    filter_upwards [hdeg, hprod, hq0, hr0, hqk] with i hi he hqzero hrzero hqi
    rw [he, natDegree_mul hqzero hrzero, hqi] at hi
    omega
  have hmul : p = polynomialGerm l 2 q * polynomialGerm l n r := by
    have hcap : ∀ᶠ i in l, (q i * r i).natDegree ≤ 2 + n := by
      filter_upwards [hqcap, hrcap] with i hi hj
      exact natDegree_mul_le.trans (Nat.add_le_add hi hj)
    rw [← polynomialGerm_mul (l : Filter ι) hqcap hrcap, ← hpu]
    exact polynomialGerm_congr (l : Filter ι) (hdeg.mono fun _ he => he.le) hcap hprod
  have hqu := not_isUnit_of_natDegree_pos (polynomialGerm l 2 q) (by
    rw [polynomialGerm_natDegree_eq l hqcap hqk hq0]
    omega)
  have hru := not_isUnit_of_natDegree_pos (polynomialGerm l n r) (by
    rw [polynomialGerm_natDegree_eq l hrcap hrk hr0]
    have hn' : 2 < n := hn'
    omega)
  exact (hp.isUnit_or_isUnit hmul).elim hqu hru

end RealAlgebraicSets
