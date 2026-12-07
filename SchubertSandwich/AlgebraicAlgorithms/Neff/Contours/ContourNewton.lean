import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.Complex.Basic

/-! # Recovering a monic factor from its power sums -/

namespace PolynomialSystems

open Finset Polynomial

noncomputable section

/-- The power sum of a finite root family, indexed with multiplicity. -/
def rootPowerSum {ι : Type*} [Fintype ι] (roots : ι → ℂ) (j : ℕ) : ℂ :=
  ∑ i, roots i ^ j

/-- The elementary symmetric value of an indexed family. -/
def rootElementary {ι : Type*} [Fintype ι] (roots : ι → ℂ) (j : ℕ) : ℂ :=
  MvPolynomial.aeval roots (MvPolynomial.esymm ι ℂ j)

/-- The index pairs on the Newton diagonal with a strictly smaller coefficient index. -/
def lowerNewtonPairs (n : ℕ) : Finset (ℕ × ℕ) :=
  (antidiagonal n).filter fun p => p.1 < n

/-- Successively solve Newton's triangular equations from the given power sums. -/
def newtonElementary {K : Type*} [Field K] (moments : ℕ → K) : ℕ → K
  | 0 => 1
  | n + 1 =>
    ((-1) ^ (n + 2) *
      ∑ p ∈ (lowerNewtonPairs (n + 1)).attach,
        (-1) ^ p.val.1 * newtonElementary moments p.val.1 * moments p.val.2) / (n + 1)
termination_by n => n
decreasing_by exact (Finset.mem_filter.mp p.property).2


/-- Newton replay commutes with coefficient-field embeddings. -/
theorem newtonElementary_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (moments : ℕ → K) (n : ℕ) :
    f (newtonElementary moments n) = newtonElementary (fun i => f (moments i)) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [newtonElementary]
    | succ n =>
      rw [newtonElementary, newtonElementary]
      simp only [map_div₀, map_mul, map_pow, map_neg, map_one, map_add, map_natCast, map_sum]
      congr 2
      apply Finset.sum_congr rfl
      intro p _
      rw [ih _ (Finset.mem_filter.mp p.property).2]

private theorem newton_identity {ι : Type*} [Fintype ι] (roots : ι → ℂ) (n : ℕ) :
    (n : ℂ) * rootElementary roots n = (-1) ^ (n + 1) *
      ∑ p ∈ lowerNewtonPairs n,
        (-1) ^ p.1 * rootElementary roots p.1 * rootPowerSum roots p.2 := by
  classical
  have h := congrArg (MvPolynomial.aeval roots (R := ℂ))
    (MvPolynomial.mul_esymm_eq_sum ι ℂ n)
  simpa only [lowerNewtonPairs, rootElementary, rootPowerSum, MvPolynomial.psum,
    map_mul, map_pow, map_natCast, map_neg, map_one, map_sum, MvPolynomial.aeval_X] using h

/-- The Newton recurrence recovers the elementary symmetric values exactly. -/
theorem newtonElementary_rootPowerSum {ι : Type*} [Fintype ι]
    (roots : ι → ℂ) (n : ℕ) :
    newtonElementary (rootPowerSum roots) n = rootElementary roots n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp only [newtonElementary, rootElementary, MvPolynomial.esymm_zero, map_one]
    | succ n =>
      rw [newtonElementary]
      have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
      have hsum :
          (∑ p ∈ (lowerNewtonPairs (n + 1)).attach,
            (-1 : ℂ) ^ p.val.1 * newtonElementary (rootPowerSum roots) p.val.1 *
              rootPowerSum roots p.val.2) =
            ∑ p ∈ lowerNewtonPairs (n + 1),
              (-1 : ℂ) ^ p.1 * rootElementary roots p.1 * rootPowerSum roots p.2 := by
        rw [← Finset.sum_attach (lowerNewtonPairs (n + 1))
          (fun p => (-1 : ℂ) ^ p.1 * rootElementary roots p.1 * rootPowerSum roots p.2)]
        apply Finset.sum_congr rfl
        intro p _
        rw [ih p.val.1 (Finset.mem_filter.mp p.property).2]
      rw [hsum, div_eq_iff hn, mul_comm (rootElementary roots _)]
      simpa only [Nat.cast_succ] using (newton_identity roots (n + 1)).symm

/-- Knowing the first n moments suffices for all Newton equations through n. -/
theorem newtonElementary_congr {first second : ℕ → ℂ} {n : ℕ}
    (h : ∀ j, 0 < j → j ≤ n → first j = second j) :
    newtonElementary first n = newtonElementary second n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => rw [newtonElementary, newtonElementary]
    | succ n =>
      rw [newtonElementary, newtonElementary]
      congr 2
      apply Finset.sum_congr rfl
      intro p _
      have hpair := Finset.mem_filter.mp p.property
      have hsum := Finset.mem_antidiagonal.mp hpair.1
      have hmoment : first p.val.2 = second p.val.2 := h _ (by omega) (by omega)
      rw [hmoment, ih _ hpair.2]
      intro j hj hj'
      exact h j hj (hj'.trans hpair.2.le)

/-- The coefficient of degree `card - j` in the monic product of the indexed linear factors. -/
theorem monic_factor_coeff_newton {ι : Type*} [Fintype ι] (roots : ι → ℂ)
    (moments : ℕ → ℂ) (j : ℕ) (hj : j ≤ Fintype.card ι)
    (hm : ∀ k, 0 < k → k ≤ j → moments k = rootPowerSum roots k) :
    (∏ i, (X - C (roots i))).coeff (Fintype.card ι - j) =
      (-1) ^ j * newtonElementary moments j := by
  classical
  rw [newtonElementary_congr hm, newtonElementary_rootPowerSum]
  let S := (univ : Finset ι).val.map roots
  have hcard : S.card = Fintype.card ι := by simp [S]
  have hindex : Fintype.card ι - j ≤ S.card := by omega
  have hprod : (∏ i, (X - C (roots i))) = (S.map fun a => X - C a).prod := by
    simp only [S, Multiset.map_map, Finset.prod, Function.comp_def]
  rw [hprod, Multiset.prod_X_sub_C_coeff S hindex, hcard, Nat.sub_sub_self hj,
    rootElementary, MvPolynomial.aeval_esymm_eq_multiset_esymm]

end

end PolynomialSystems
