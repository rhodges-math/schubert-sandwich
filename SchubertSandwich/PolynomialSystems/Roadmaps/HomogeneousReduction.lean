import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Nullstellensatz

/-! # Power reductions from homogeneous leading equations -/

namespace PolynomialSystems

open Finset MvPolynomial

variable {σ K : Type*}

section Degree

variable [CommRing K]

private theorem homogeneousComponent_mul_right {q : MvPolynomial σ K} {m : ℕ}
    (hq : q.IsHomogeneous m) (p : MvPolynomial σ K) (n : ℕ) :
    homogeneousComponent n (p * q) =
      if m ≤ n then homogeneousComponent (n - m) p * q else 0 := by
  classical
  induction p using MvPolynomial.induction_on' with
  | monomial e a =>
    have hm : (monomial e a : MvPolynomial σ K).IsHomogeneous e.degree :=
      isHomogeneous_monomial _ rfl
    rw [homogeneousComponent_of_mem (hm.mul hq), homogeneousComponent_of_mem hm]
    by_cases hmn : m ≤ n
    · by_cases h : n = e.degree + m
      · simp [h]
      · have h' : n - m ≠ e.degree := by omega
        simp [hmn, h, h']
    · have h : n ≠ e.degree + m := by omega
      simp [hmn, h]
  | add p r hp hr =>
    rw [add_mul, map_add, hp, hr]
    split_ifs <;> simp [add_mul]

/-- Removing the top homogeneous component strictly lowers a positive
degree bound. -/
theorem totalDegree_sub_homogeneousComponent_lt (p : MvPolynomial σ K)
    {n : ℕ} (hn : 0 < n) (hp : p.totalDegree ≤ n) :
    (p - homogeneousComponent n p).totalDegree < n := by
  let q := p - homogeneousComponent n p
  have hq : q.totalDegree ≤ n := (totalDegree_sub _ _).trans
    (max_le hp (homogeneousComponent_isHomogeneous _ _).totalDegree_le)
  change q.totalDegree < n
  rw [totalDegree, Finset.sup_lt_iff hn]
  intro e he
  have hle : e.degree ≤ n := (le_totalDegree he).trans hq
  by_contra! hn'
  have he' : e.degree = n := le_antisymm hle hn'
  exact (mem_support_iff.mp he) (by simp [q, coeff_homogeneousComponent, he'])

/-- A coordinate power in a homogeneous ideal can use homogeneous
multipliers of the complementary degrees. -/
theorem exists_homogeneous_power_combination {ι : Type*} [Fintype ι]
    (top : ι → MvPolynomial σ K) (degree : ι → ℕ) (htop : ∀ i, (top i).IsHomogeneous (degree i))
    (j : σ) {n : ℕ} (hpow : X j ^ n ∈ Ideal.span (Set.range top)) :
    ∃ c : ι → MvPolynomial σ K,
      (∀ i, degree i ≤ n → (c i).IsHomogeneous (n - degree i)) ∧
      (∀ i, n < degree i → c i = 0) ∧
      (∑ i, c i * top i) = X j ^ n := by
  classical
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hpow
  let c' (i : ι) := if degree i ≤ n then homogeneousComponent (n - degree i) (c i) else 0
  refine ⟨c', fun i hi => ?_, fun i hi => by simp [c', hi.not_ge], ?_⟩
  · simpa [c', hi] using homogeneousComponent_isHomogeneous (n - degree i) (c i)
  have heq := congrArg (homogeneousComponent (σ := σ) (R := K) n) hc
  rw [map_sum,
    homogeneousComponent_of_mem (isHomogeneous_X_pow (R := K) j n), ite_eq_left rfl] at heq
  convert heq using 1
  apply sum_congr rfl
  intro i _
  rw [homogeneousComponent_mul_right (htop i)]
  by_cases h : degree i ≤ n <;> simp [c', h]

/-- A power in the ideal of the leading homogeneous equations lifts
to an equation of the original ideal with that leading power. -/
theorem exists_lower_terms_of_homogeneous_power {ι : Type*} [Fintype ι]
    (f : ι → MvPolynomial σ K) (degree : ι → ℕ) (hdegree : ∀ i, (f i).totalDegree ≤ degree i)
    (j : σ) {n : ℕ} (hn : 0 < n)
    (hpow : X j ^ n ∈ Ideal.span (Set.range (fun i => homogeneousComponent (degree i) (f i)))) :
    ∃ q : MvPolynomial σ K, q.totalDegree < n ∧
      X j ^ n + q ∈ Ideal.span (Set.range f) := by
  classical
  let top (i : ι) := homogeneousComponent (degree i) (f i)
  obtain ⟨c', hhom, hsmall, hctop⟩ := exists_homogeneous_power_combination top degree
    (fun _ => homogeneousComponent_isHomogeneous _ _) j hpow
  let q := ∑ i, c' i * (f i - top i)
  have hq : q.totalDegree < n := by
    apply lt_of_le_of_lt (totalDegree_finsetSum_le (d := n - 1) (s := univ) ?_) (by omega)
    intro i _
    by_cases hi : degree i ≤ n
    · by_cases hz : degree i = 0
      · have hf : (f i).totalDegree = 0 := Nat.eq_zero_of_le_zero (hz ▸ hdegree i)
        have hh : top i = f i := by
          dsimp [top]
          rw [hz, homogeneousComponent_of_mem (isHomogeneous_of_totalDegree_zero σ hf),
            ite_eq_left rfl]
        simp [hh]
      · have hc'd : (c' i).totalDegree ≤ n - degree i := (hhom i hi).totalDegree_le
        have htail : (f i - top i).totalDegree < degree i :=
          totalDegree_sub_homogeneousComponent_lt (f i) (Nat.pos_of_ne_zero hz) (hdegree i)
        exact (totalDegree_mul _ _).trans (by omega)
    · simp [hsmall i (lt_of_not_ge hi)]
  refine ⟨q, hq, ?_⟩
  have hsum : (∑ i, c' i * f i) = X j ^ n + q := by
    calc
      _ = ∑ i, (c' i * top i + c' i * (f i - top i)) :=
        sum_congr rfl fun i _ => by ring
      _ = _ := by rw [sum_add_distrib, hctop]
  rw [← hsum]
  apply Ideal.sum_mem
  intro i _
  exact (Ideal.span (Set.range f)).mul_mem_left _ (Ideal.subset_span (Set.mem_range_self i))

end Degree

end PolynomialSystems
