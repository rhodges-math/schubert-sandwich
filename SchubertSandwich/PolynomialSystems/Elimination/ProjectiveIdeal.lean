import SchubertSandwich.PolynomialSystems.Elimination.HomogeneousCombinations
import SchubertSandwich.PolynomialSystems.Relations
import Mathlib.RingTheory.Nullstellensatz

/-! # Homogeneous coefficient certificates for systems with no projective zero -/

namespace PolynomialSystems

open MvPolynomial

variable {K σ : Type*} [Field K] [Fintype σ]

/-- When the only possible common zero is the origin, some common positive power of every
coordinate belongs to the ideal. -/
theorem exists_pure_powers_mem [IsAlgClosed K] (I : Ideal (MvPolynomial σ K))
    (hI : MvPolynomial.zeroLocus K I ⊆ ({0} : Set (σ → K))) :
    ∃ m : ℕ, 0 < m ∧ ∀ i : σ, (X i : MvPolynomial σ K) ^ m ∈ I := by
  classical
  have hrad (i : σ) : (X i : MvPolynomial σ K) ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K) I, mem_vanishingIdeal_iff]
    intro x hx
    have hx0 : x = 0 := Set.mem_singleton_iff.mp (hI hx)
    simp [hx0]
  choose p hp using fun i => Ideal.mem_radical_iff.mp (hrad i)
  let m := Finset.univ.sup p + 1
  refine ⟨m, by omega, fun i => ?_⟩
  have hpi : p i ≤ m := (Finset.le_sup (Finset.mem_univ i)).trans (by omega)
  have hm := Ideal.mul_mem_right (X i ^ (m - p i)) I (hp i)
  rw [← pow_add, Nat.add_sub_of_le hpi] at hm
  exact hm

/-- A sufficiently high-degree monomial is a multiple of one of the named pure powers. -/
theorem homogeneous_monomial_mem_of_powers (I : Ideal (MvPolynomial σ K))
    (m : ℕ) (hp : ∀ i : σ, (X i : MvPolynomial σ K) ^ m ∈ I) {e : σ →₀ ℕ}
    (he : Fintype.card σ * (m - 1) < e.degree) : (monomial e 1 : MvPolynomial σ K) ∈ I := by
  classical
  have hlarge : ∃ i, m ≤ e i := by
    by_contra! hs
    have hb := boundedExponent_sum_le (D := fun _ => m) ⟨e, hs⟩
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← Finsupp.degree_eq_sum] at hb
    exact (not_le_of_gt he) (by simpa [exponentBoxDegree, Nat.mul_comm] using hb)
  obtain ⟨i, hi⟩ := hlarge
  let r := e - Finsupp.single i m
  have hr : r + Finsupp.single i m = e :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi)
  have hfactor : (monomial r 1 : MvPolynomial σ K) * X i ^ m = monomial e 1 := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, hr, mul_one]
  rw [← hfactor]
  exact I.mul_mem_left _ (hp i)

/-- The common zero condition supplies a finite degree at which homogeneous multiples of
the given equations span every monomial of that degree. -/
theorem exists_projective_certificate_degree [IsAlgClosed K] {ι : Type*} [Fintype ι]
    (f : ι → MvPolynomial σ K) (d : ι → ℕ) (hf : ∀ i, (f i).IsHomogeneous (d i))
    (hzero : MvPolynomial.zeroLocus K (Ideal.span (Set.range f)) ⊆ ({0} : Set (σ → K))) :
    ∃ M : ℕ, (∀ i, d i ≤ M) ∧ ∀ (e : σ →₀ ℕ), e.degree = M →
      ∃ c : ι → MvPolynomial σ K, (∀ i, (c i).IsHomogeneous (M - d i)) ∧
        (∑ i, c i * f i) = monomial e 1 := by
  classical
  obtain ⟨m, _, hm⟩ := exists_pure_powers_mem (Ideal.span (Set.range f)) hzero
  let M := max (Finset.univ.sup d) (Fintype.card σ * (m - 1) + 1)
  have hM (i : ι) : d i ≤ M := (Finset.le_sup (Finset.mem_univ i)).trans (le_max_left _ _)
  refine ⟨M, hM, fun e he => ?_⟩
  apply exists_homogeneous_ideal_combination f d hf hM (isHomogeneous_monomial 1 he)
  apply homogeneous_monomial_mem_of_powers _ m hm
  rw [he]
  exact (Nat.lt_succ_self _).trans_le (le_max_right _ _)

end PolynomialSystems
