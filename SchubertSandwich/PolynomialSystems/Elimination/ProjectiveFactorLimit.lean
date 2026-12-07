import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveLinear
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Limits of factorizations into nonzero projective linear forms -/

namespace PolynomialSystems

open MvPolynomial Filter Topology

variable {σ ι : Type*} [Fintype σ] [Fintype ι]

private theorem projectiveProduct_isHomogeneous (v : ι → σ → ℂ) :
    (∏ i, projectiveLinear (v i)).IsHomogeneous (Fintype.card ι) := by
  have h := IsHomogeneous.prod Finset.univ (fun i => projectiveLinear (v i)) (fun _ => 1)
    (fun i _ => projectiveLinear_isHomogeneous (v i))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Nat.cast_id] using h

private theorem continuous_projectiveProduct_eval (u : σ → ℂ) :
    Continuous (fun q : ι → σ → ℂ => aeval u (∏ i, projectiveLinear (q i))) := by
  simp only [map_prod, aeval_projectiveLinear]
  apply continuous_finsetProd _
  intro i _
  apply continuous_finsetSum _
  intro j _
  have hi : Continuous (fun q : ι → σ → ℂ => q i) := continuous_apply i
  have hj : Continuous (fun x : σ → ℂ => x j) := continuous_apply j
  exact (hj.comp hi).mul continuous_const

/-- Pointwise convergence of the product and the polynomial determines the scalar by any
evaluation where the limiting product of forms is nonzero. -/
theorem projective_factorization_of_limit {α : Type*} {l : Filter α} [l.NeBot]
    (R : MvPolynomial σ ℂ) (hR : R.IsHomogeneous (Fintype.card ι)) (hR0 : R ≠ 0)
    (f : α → MvPolynomial σ ℂ) (c : α → ℂ) (q : α → ι → σ → ℂ) (v : ι → σ → ℂ)
    (hv : ∀ i, v i ≠ 0) (hq : Tendsto q l (𝓝 v))
    (hf : ∀ u : σ → ℂ, Tendsto (fun a => aeval u (f a)) l (𝓝 (aeval u R)))
    (heq : ∀ a, f a = C (c a) * ∏ i, projectiveLinear (q a i)) :
    ∃ s : ℂ, s ≠ 0 ∧ R = C s * ∏ i, projectiveLinear (v i) := by
  let P := ∏ i, projectiveLinear (v i)
  have hP : P.IsHomogeneous (Fintype.card ι) := projectiveProduct_isHomogeneous v
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => projectiveLinear_ne_zero (hv i)
  obtain ⟨u, hu⟩ : ∃ u : σ → ℂ, aeval u P ≠ 0 := by
    by_contra! he
    exact hP0 (hP.eq_zero_of_forall_eval_eq_zero he)
  let b := fun (u' : σ → ℂ) a => aeval u' (∏ i, projectiveLinear (q a i))
  have hb (u' : σ → ℂ) : Tendsto (b u') l (𝓝 (aeval u' P)) :=
    ((continuous_projectiveProduct_eval u').tendsto v).comp hq
  have hnonzero : ∀ᶠ a in l, b u a ≠ 0 := (hb u).eventually_ne hu
  let s := aeval u R / aeval u P
  have hcs : Tendsto c l (𝓝 s) := by
    have ht := (hf u).div (hb u) hu
    apply ht.congr'
    filter_upwards [hnonzero] with a ha
    change aeval u (f a) / b u a = c a
    rw [heq a, map_mul, aeval_C, Algebra.algebraMap_self_apply]
    change c a * b u a / b u a = c a
    exact mul_div_cancel_right₀ _ ha
  have hvalue (u' : σ → ℂ) : aeval u' R = aeval u' (C s * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_self_apply]
    apply tendsto_nhds_unique (hf u')
    apply (hcs.mul (hb u')).congr'
    filter_upwards [] with a
    rw [heq a, map_mul, aeval_C, Algebra.algebraMap_self_apply]
  have hprod : R = C s * P := by
    apply sub_eq_zero.mp
    have hscaled : (C s * P).IsHomogeneous (Fintype.card ι) := by
      simpa only [zero_add] using (isHomogeneous_C σ s).mul hP
    apply (hR.sub hscaled).eq_zero_of_forall_eval_eq_zero
    intro u'
    change aeval u' (R - C s * P) = 0
    rw [map_sub, hvalue, sub_self]
  refine ⟨s, ?_, hprod⟩
  intro hs
  apply hR0
  rw [hprod, hs, map_zero, zero_mul]

end PolynomialSystems
