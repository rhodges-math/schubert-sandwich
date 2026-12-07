import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveIdeal
import SchubertSandwich.PolynomialSystems.Elimination.AffineInfinity
import SchubertSandwich.PolynomialSystems.Truncation
import SchubertSandwich.PolynomialSystems.Evaluation
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Finite affine quotients for systems with no zeros at infinity -/

namespace PolynomialSystems

open MvPolynomial

variable {σ ι K : Type*} [Field K] [Fintype σ] [Fintype ι]

private theorem degree_le_pred_of_top_zero (p : MvPolynomial σ K) {M : ℕ} (hM : 0 < M)
    (hdegree : p.totalDegree ≤ M) (htop : homogeneousComponent M p = 0) : p.totalDegree ≤ M - 1 :=
      by
  apply Finset.sup_le
  intro e he
  have heDeg : e.degree = e.sum (fun _ a => a) := by
    rw [Finsupp.degree_eq_sum, Finsupp.sum_fintype _ _ (fun _ => rfl)]
  have hdeg : e.degree ≤ M := heDeg.symm ▸ (le_totalDegree he).trans hdegree
  rw [← heDeg]
  by_contra! hn
  have heq : e.degree = M := by omega
  have hc := congrArg (fun q : MvPolynomial σ K => q.coeff e) htop
  rw [coeff_homogeneousComponent, heq, ite_eq_left rfl] at hc
  exact (mem_support_iff.mp he) (by simpa using hc)

variable [IsAlgClosed K]

/-- If the top homogeneous parts have only the origin as a common zero, a finite
total-degree truncation spans the quotient by the original equations. -/
theorem finite_affine_quotient_of_leading_zero (f : ι → MvPolynomial σ K) (d : ι → ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ d i) (hpositive : ∃ i, 0 < d i)
    (hzero : ∀ x : σ → K, (∀ i, aeval x (homogeneousComponent (d i) (f i)) = 0) → x = 0) :
    Module.Finite K (MvPolynomial σ K ⧸ Ideal.span (Set.range f)) := by
  classical
  let g := fun i => homogeneousComponent (d i) (f i)
  let J := Ideal.span (Set.range g)
  let I := Ideal.span (Set.range f)
  have hg : ∀ i, (g i).IsHomogeneous (d i) := fun i => homogeneousComponent_isHomogeneous _ _
  have hz : zeroLocus K J ⊆ ({0} : Set (σ → K)) := by
    intro x hx
    exact hzero x fun i => hx _ (Ideal.subset_span (Set.mem_range_self i))
  obtain ⟨M, hdM, hM⟩ := exists_projective_certificate_degree g d hg hz
  obtain ⟨i₀, hi₀⟩ := hpositive
  have hm : 0 < M := hi₀.trans_le (hdM i₀)
  let m := M - 1
  have heM : m + 1 = M := Nat.sub_add_cancel hm
  let π := Ideal.Quotient.mkₐ K I
  have hcomb (p : MvPolynomial σ K) : homogeneousComponent M p ∈ J := by
    let top := homogeneousComponent M p
    have htop : top.IsHomogeneous M := homogeneousComponent_isHomogeneous _ _
    change top ∈ J
    rw [top.as_sum]
    apply Submodule.sum_mem _
    intro e he
    have he' : e.degree = M := by
      rw [Finsupp.degree_apply]
      exact (htop.degree_eq_sum_deg_support he).symm
    obtain ⟨c, _, hc⟩ := hM e he'
    have hmon : (monomial e (1 : K)) ∈ J := by
      rw [← hc]
      exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨c, rfl⟩
    have hmul := J.mul_mem_left (C (top.coeff e)) hmon
    rwa [C_mul_monomial, mul_one] at hmul
  have hs : (restrictTotalDegree σ K (m + 1)).map π.toLinearMap ≤
      (restrictTotalDegree σ K m).map π.toLinearMap := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨c, hcdegree, hc⟩ := exists_homogeneous_ideal_combination g d hg hdM
      (homogeneousComponent_isHomogeneous M p) (hcomb p)
    let r := ∑ i, c i * f i
    have hrI : r ∈ I := Ideal.mem_span_range_iff_exists_fun.mpr ⟨c, rfl⟩
    have hrM : r.totalDegree ≤ M := by
      apply totalDegree_finsetSum_le
      intro i _
      exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hcdegree i).totalDegree_le (hf i)).trans
        (Nat.sub_add_cancel (hdM i)).le)
    have hrtop : homogeneousComponent M r = homogeneousComponent M p := by
      change homogeneousComponent M (∑ i, c i * f i) = _
      rw [map_sum, ← hc]
      apply Finset.sum_congr rfl
      intro i _
      have hdi : d i ≤ M := hdM i
      rw [mul_comm, homogeneousComponent_mul_right (hcdegree i) (Nat.sub_le _ _),
        show M - (M - d i) = d i by omega, mul_comm]
    have hpM : p.totalDegree ≤ M := heM ▸ (mem_restrictTotalDegree σ (m + 1) p).mp hp
    have hqM := (totalDegree_sub p r).trans (max_le hpM hrM)
    have hqtop : homogeneousComponent M (p - r) = 0 := by rw [map_sub, hrtop, sub_self]
    refine ⟨p - r, (mem_restrictTotalDegree σ m _).mpr
      (degree_le_pred_of_top_zero _ hm hqM hqtop), ?_⟩
    change π (p - r) = π p
    rw [map_sub, show π r = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hrI, sub_zero]
  have htop := quotient_truncation_eq_top I m hs
  apply Module.Finite.of_surjective ((π.toLinearMap).domRestrict (restrictTotalDegree σ K m))
  intro a
  have ha : a ∈ (restrictTotalDegree σ K m).map π.toLinearMap := by rw [htop]; trivial
  obtain ⟨p, hp, he⟩ := ha
  exact ⟨⟨p, hp⟩, he⟩

/-- No zeros at infinity implies a finite set of affine solutions. -/
theorem finite_affine_zeros_of_leading_zero (f : ι → MvPolynomial σ K) (d : ι → ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ d i) (hpositive : ∃ i, 0 < d i)
    (hzero : ∀ x : σ → K, (∀ i, aeval x (homogeneousComponent (d i) (f i)) = 0) → x = 0) :
    {x : σ → K | ∀ i, aeval x (f i) = 0}.Finite := by
  let : Module.Finite K (MvPolynomial σ K ⧸ Ideal.span (Set.range f)) :=
    finite_affine_quotient_of_leading_zero f d hf hpositive hzero
  apply (finite_zeroLocus (Ideal.span (Set.range f))).subset
  intro x hx p hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hp
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_mul, hx i, mul_zero]

/-- A polynomial family with one specialization free of zeros at infinity has
finite affine fibers away from the roots of one nonzero parameter polynomial. -/
theorem exists_finite_affine_fiber_certificate (F : ι → MvPolynomial σ (Polynomial K))
    (d : ι → ℕ) (base : K) (hf : ∀ t i, (specializePolynomial t (F i)).totalDegree ≤ d i)
    (hpositive : ∃ i, 0 < d i)
    (hbase : ∀ x : σ → K, (∀ i,
      aeval x (homogeneousComponent (d i) (specializePolynomial base (F i))) = 0) → x = 0) :
    ∃ q : Polynomial K, q.eval base = 1 ∧ ∀ t, q.eval t ≠ 0 →
      {x : σ → K | ∀ i, aeval x (specializePolynomial t (F i)) = 0}.Finite := by
  obtain ⟨q, hq, hgood⟩ := exists_infinity_exception_polynomial F d base hbase
  refine ⟨q, hq, fun t ht => finite_affine_zeros_of_leading_zero _ d (hf t) hpositive ?_⟩
  intro x hx
  have h := hgood t ht (projectiveLift 0 x) rfl (fun i => by
    rw [aeval_homogenizeAt_infinity]
    exact hx i)
  funext j
  exact congrFun h (some j)

end PolynomialSystems
