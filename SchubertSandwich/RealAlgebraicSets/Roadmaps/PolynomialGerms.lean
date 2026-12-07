import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Order.Filter.FilterProduct

/-! # A representative for a polynomial over an ordered germ field

The representable families are the ones of bounded degree. Equalities and
products of such families commute with taking their coefficient germs.
-/

namespace RealAlgebraicSets

open Filter Polynomial

variable {ι K : Type*} [CommRing K]

/-- Take the germs of the first `N + 1` coefficients of a family of polynomials. -/
noncomputable def polynomialGerm (l : Filter ι) (N : ℕ) (p : ι → Polynomial K) :
    Polynomial (Germ l K) :=
  ∑ j ∈ Finset.range (N + 1), monomial j ((fun i => (p i).coeff j) : Germ l K)

/-- The polynomial obtained from the first coefficients has degree at most their cap. -/
theorem polynomialGerm_natDegree_le (l : Filter ι) (N : ℕ) (p : ι → Polynomial K) :
    (polynomialGerm l N p).natDegree ≤ N := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))

/-- If the degree bound eventually holds, no coefficient is lost. -/
theorem coeff_polynomialGerm (l : Filter ι) {N : ℕ} {p : ι → Polynomial K}
    (hN : ∀ᶠ i in l, (p i).natDegree ≤ N) (j : ℕ) :
    (polynomialGerm l N p).coeff j = ((fun i => (p i).coeff j) : Germ l K) := by
  by_cases hj : j ≤ N
  · simp [polynomialGerm, finsetSum_coeff, coeff_monomial, Finset.mem_range.mpr
      (Nat.lt_succ_iff.mpr hj)]
  · rw [coeff_eq_zero_of_natDegree_lt ((polynomialGerm_natDegree_le l N p).trans_lt
      (Nat.lt_of_not_ge hj))]
    apply Germ.coe_eq.mpr
    filter_upwards [hN] with i hi
    exact (coeff_eq_zero_of_natDegree_lt (hi.trans_lt (Nat.lt_of_not_ge hj))).symm

/-- Every polynomial over the germ field has a family of representatives
whose degrees are eventually equal to its degree. -/
theorem exists_polynomialGerm (l : Ultrafilter ι) {p : Polynomial (Germ (l : Filter ι) K)}
    (hp : p ≠ 0) : ∃ q : ι → Polynomial K,
      (∀ᶠ i in l, (q i).natDegree = p.natDegree) ∧
        polynomialGerm l p.natDegree q = p := by
  classical
  have hrep (j : ℕ) : ∃ a : ι → K, (a : Germ (l : Filter ι) K) = p.coeff j :=
    Quot.exists_rep (p.coeff j)
  choose a ha using hrep
  let q (i : ι) : Polynomial K := ∑ j ∈ Finset.range (p.natDegree + 1), monomial j (a j i)
  have hcap (i : ι) : (q i).natDegree ≤ p.natDegree := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hcoeff (i : ι) (j : ℕ) (hj : j ≤ p.natDegree) : (q i).coeff j = a j i := by
    simp [q, finsetSum_coeff, coeff_monomial, Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj)]
  have htop : ∀ᶠ i in l, a p.natDegree i ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro h
    have hz : (a p.natDegree : Germ (l : Filter ι) K) = 0 := Germ.coe_eq.mpr h
    exact (leadingCoeff_ne_zero.mpr hp) ((ha _).symm.trans hz)
  refine ⟨q, htop.mono (fun i hi =>
    natDegree_eq_of_le_of_coeff_ne_zero (hcap i) (by rwa [hcoeff i _ le_rfl])), ?_⟩
  ext j
  rw [coeff_polynomialGerm l (.of_forall hcap)]
  by_cases hj : j ≤ p.natDegree
  · exact (Germ.coe_eq.mpr (.of_forall fun i => hcoeff i j hj)).trans (ha j)
  · rw [coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hj)]
    exact Germ.coe_eq.mpr (.of_forall fun i =>
      coeff_eq_zero_of_natDegree_lt ((hcap i).trans_lt (Nat.lt_of_not_ge hj)))

/-- Polynomial germs agree when their representative families eventually agree. -/
theorem polynomialGerm_congr (l : Filter ι) {M N : ℕ} {p q : ι → Polynomial K}
    (hM : ∀ᶠ i in l, (p i).natDegree ≤ M) (hN : ∀ᶠ i in l, (q i).natDegree ≤ N)
    (h : ∀ᶠ i in l, p i = q i) :
    polynomialGerm l M p = polynomialGerm l N q := by
  ext j
  rw [coeff_polynomialGerm l hM, coeff_polynomialGerm l hN]
  exact Germ.coe_eq.mpr (h.mono fun i hi => congrArg (fun r : Polynomial K => r.coeff j) hi)

/-- The polynomial germ of bounded-degree products is the product of the germs. -/
theorem polynomialGerm_mul (l : Filter ι) {M N : ℕ} {p q : ι → Polynomial K}
    (hM : ∀ᶠ i in l, (p i).natDegree ≤ M) (hN : ∀ᶠ i in l, (q i).natDegree ≤ N) :
    polynomialGerm l (M + N) (fun i => p i * q i) =
        polynomialGerm l M p * polynomialGerm l N q := by
  have hdeg : ∀ᶠ i in l, (p i * q i).natDegree ≤ M + N := by
    filter_upwards [hM, hN] with i hi hj
    exact natDegree_mul_le.trans (Nat.add_le_add hi hj)
  ext j
  rw [coeff_polynomialGerm l hdeg]
  conv_rhs => rw [coeff_mul]
  let g := Germ.coeRingHom l (R := K)
  change g (fun i => (p i * q i).coeff j) = _
  calc
    _ = g (∑ k ∈ Finset.antidiagonal j, fun i => (p i).coeff k.1 * (q i).coeff k.2) := by
      congr 1
      funext i
      simp [coeff_mul]
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [coeff_polynomialGerm l hM, coeff_polynomialGerm l hN]
      change g ((fun i => (p i).coeff k.1) * (fun i => (q i).coeff k.2)) =
        g (fun i => (p i).coeff k.1) * g (fun i => (q i).coeff k.2)
      exact map_mul g _ _

/-- An eventually constant degree, together with an eventually nonzero leading
coefficient, is the degree of the polynomial germ. -/
theorem polynomialGerm_natDegree_eq (l : Ultrafilter ι) {N n : ℕ}
    {p : ι → Polynomial K} (hN : ∀ᶠ i in l, (p i).natDegree ≤ N)
    (hn : ∀ᶠ i in l, (p i).natDegree = n) (hp : ∀ᶠ i in l, p i ≠ 0) :
    (polynomialGerm l N p).natDegree = n := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_polynomialGerm (l : Filter ι) hN]
    apply Germ.coe_eq.mpr
    exact hn.mono fun i hi => coeff_eq_zero_of_natDegree_lt (hi.symm ▸ hj)
  · rw [coeff_polynomialGerm (l : Filter ι) hN]
    intro hz
    have hzero : ∀ᶠ i in l, (p i).coeff n = 0 := Germ.coe_eq.mp hz
    obtain ⟨i, ⟨hi, hi'⟩, hz'⟩ := ((hn.and hp).and hzero).exists
    exact leadingCoeff_ne_zero.mpr hi' (by simpa [leadingCoeff, hi] using hz')

end RealAlgebraicSets
