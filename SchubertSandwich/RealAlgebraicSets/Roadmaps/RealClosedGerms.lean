import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.IsRealClosed.Basic
import Mathlib.Order.Filter.FilterProduct

/-! # Real closedness of ordered germ fields

The finitely many coefficients of an odd-degree polynomial have sequence
representatives. Its highest coefficient is eventually nonzero, so
eventual real roots lift to a root in the ultraproduct.
-/

namespace RealAlgebraicSets

open Filter Polynomial

variable {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

private theorem isSquare_germ_of_nonneg (l : Ultrafilter ι) {x : Germ (l : Filter ι) K}
    (hx : 0 ≤ x) : IsSquare x := by
  classical
  obtain ⟨f, rfl⟩ := Quot.exists_rep x
  have hf : ∀ᶠ i in l, 0 ≤ f i := Germ.coe_le.mp hx
  let v (i : ι) : K :=
    if h : 0 ≤ f i then (IsSquare.of_nonneg h).choose else 0
  refine ⟨(v : Germ (l : Filter ι) K), Germ.coe_eq.mpr ?_⟩
  filter_upwards [hf] with i hi
  simpa [v, hi] using (IsSquare.of_nonneg hi).choose_spec

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem exists_root_germ_of_odd (l : Ultrafilter ι)
    {p : Polynomial (Germ (l : Filter ι) K)} (hodd : Odd p.natDegree) : ∃ a, p.IsRoot a := by
  classical
  have hp : p ≠ 0 := by
    intro h
    simp [h] at hodd
  let n := p.natDegree
  have hrepr (j : ℕ) : ∃ a : ι → K, (a : Germ (l : Filter ι) K) = p.coeff j :=
    Quot.exists_rep (p.coeff j)
  choose a ha using hrepr
  let q (i : ι) : Polynomial K := ∑ j ∈ Finset.range (n + 1), monomial j (a j i)
  have hcap (i : ι) : (q i).natDegree ≤ n := by
    apply natDegree_sum_le_of_forall_le
    intro j hj
    exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hcoeff (i : ι) : (q i).coeff n = a n i := by simp [q, finsetSum_coeff, coeff_monomial]
  have htop : ∀ᶠ i in l, a n i ≠ 0 := by
    apply Ultrafilter.eventually_not.mpr
    intro h
    have hz : (a n : Germ (l : Filter ι) K) = 0 := Germ.coe_eq.mpr h
    exact (leadingCoeff_ne_zero.mpr hp) ((ha n).symm.trans hz)
  have hdegree : ∀ᶠ i in l, (q i).natDegree = n :=
    htop.mono fun i hi => natDegree_eq_of_le_of_coeff_ne_zero (hcap i) (by rwa [hcoeff])
  have hroots : ∀ᶠ i in l, ∃ u, (q i).IsRoot u :=
    hdegree.mono fun i hi => IsRealClosed.exists_isRoot_of_odd_natDegree (hi.symm ▸ hodd)
  let v (i : ι) : K := if h : ∃ u, (q i).IsRoot u then h.choose else 0
  have hv : ∀ᶠ i in l, (q i).eval (v i) = 0 := by
    filter_upwards [hroots] with i hi
    rw [show v i = hi.choose from dite_eq_left hi]
    exact hi.choose_spec
  let germ := Germ.coeRingHom (l : Filter ι) (R := K)
  have heval : p.eval (germ v) = germ (fun i => (q i).eval (v i)) := by
    rw [eval_eq_sum_range]
    change (∑ j ∈ Finset.range (n + 1), p.coeff j * germ v ^ j) = _
    calc
      _ = ∑ j ∈ Finset.range (n + 1), germ (a j * v ^ j) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [map_mul, map_pow, ← ha j]
        rfl
      _ = germ (∑ j ∈ Finset.range (n + 1), a j * v ^ j) := by rw [map_sum]
      _ = _ := by
        congr 1
        funext i
        simp [q, eval_finsetSum, eval_monomial]
  exact ⟨germ v, heval.trans (Germ.coe_eq.mpr hv)⟩

/-- The ultraproduct of a real closed ordered field is real closed. -/
theorem isRealClosed_germ (l : Ultrafilter ι) : IsRealClosed (Germ (l : Filter ι) K) :=
  IsRealClosed.of_linearOrderedField (isSquare_germ_of_nonneg l) (exists_root_germ_of_odd l)

end RealAlgebraicSets
