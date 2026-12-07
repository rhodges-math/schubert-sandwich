import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.List.OfFn

/-! # Limits of complete root arrays for fixed-degree monic polynomials -/

namespace PolynomialSystems

open Polynomial Set Filter Topology

variable {d : ℕ}

/-- A complete root array of a monic complex polynomial lists its roots with
multiplicity and gives its product of linear factors. -/
theorem exists_monic_root_array (p : Polynomial ℂ) (hp : p.Monic) (hd : p.natDegree = d) :
    ∃ r : Fin d → ℂ, (List.ofFn r : Multiset ℂ) = p.roots ∧
      p = ∏ i, (X - C (r i)) := by
  classical
  let roots := p.roots.toList
  have hLength : roots.length = d := by
    rw [show roots.length = p.roots.card from Multiset.length_toList _,
      IsAlgClosed.card_roots_eq_natDegree, hd]
  let r : Fin d → ℂ := fun i => roots.get (Fin.cast hLength.symm i)
  have hList : List.ofFn r = roots :=
    (List.ofFn_congr hLength roots.get).symm.trans (List.ofFn_get roots)
  refine ⟨r, ?_, ?_⟩
  · rw [hList]
    exact Multiset.coe_toList _
  · have hProd : ∏ i, (X - C (r i)) = (p.roots.map (fun z => X - C z)).prod := by
      rw [← List.prod_ofFn]
      change (List.ofFn ((fun z : ℂ => X - C z) ∘ r)).prod = _
      rw [← List.map_ofFn, hList]
      exact Multiset.prod_map_toList _ _
    rw [hProd]
    exact (IsAlgClosed.splits p).eq_prod_roots_of_monic hp

private theorem tendsto_eval_of_bounded_degree (q : ℕ → Polynomial ℂ) (p : Polynomial ℂ)
    (hQ : ∀ k, (q k).natDegree = d) (hP : p.natDegree = d)
    (hCoeff : ∀ j ≤ d, Tendsto (fun k => (q k).coeff j) atTop (𝓝 (p.coeff j))) (z : ℂ) :
    Tendsto (fun k => (q k).eval z) atTop (𝓝 (p.eval z)) := by
  have h₁ (k : ℕ) : (q k).eval z = ∑ j ∈ Finset.range (d + 1), (q k).coeff j * z ^ j := by
    rw [eval_eq_sum_range, hQ k]
  have h₂ : p.eval z = ∑ j ∈ Finset.range (d + 1), p.coeff j * z ^ j := by
    rw [eval_eq_sum_range, hP]
  simp only [h₁, h₂]
  exact tendsto_finsetSum _ (fun j hj =>
    (hCoeff j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul_const _)

private theorem uniform_cauchy_bound (q : ℕ → Polynomial ℂ) (p : Polynomial ℂ)
    (hQ : ∀ k, (q k).Monic) (hD : ∀ k, (q k).natDegree = d)
    (hCoeff : ∀ j ≤ d, Tendsto (fun k => (q k).coeff j) atTop (𝓝 (p.coeff j))) :
    ∃ B : NNReal, ∀ k, (q k).cauchyBound ≤ B := by
  have hB (j : Fin d) : ∃ B : NNReal, ∀ k, ‖(q k).coeff j.val‖₊ ≤ B := by
    have h := Metric.isBounded_range_of_tendsto
      (fun k => (q k).coeff j.val) (hCoeff j.val j.isLt.le)
    obtain ⟨r, hr⟩ := h.subset_closedBall (0 : ℂ)
    refine ⟨Real.toNNReal r, fun k => ?_⟩
    have hkn := hr (mem_range_self k)
    rw [Metric.mem_closedBall, dist_zero_right] at hkn
    have h' : ‖(q k).coeff j.val‖ ≤ (Real.toNNReal r : ℝ) := by
      rw [Real.coe_toNNReal r ((norm_nonneg _).trans hkn)]
      exact hkn
    exact NNReal.coe_le_coe.mp h'
  choose b hb using hB
  let B := Finset.univ.sup b
  refine ⟨B + 1, fun k => ?_⟩
  simp only [cauchyBound, hQ k, Monic.leadingCoeff, nnnorm_one, div_one, hD k]
  apply add_le_add_left
  apply Finset.sup_le
  intro j hj
  let i : Fin d := ⟨j, Finset.mem_range.mp hj⟩
  exact (hb i k).trans (Finset.le_sup (f := b) (Finset.mem_univ i))

/-- Along a coefficient-convergent sequence of fixed-degree monic polynomials,
every enumeration of the roots has a coordinatewise convergent subsequence
whose limiting array again lists the roots of the limiting polynomial. -/
theorem exists_monic_root_array_subsequence (q : ℕ → Polynomial ℂ) (p : Polynomial ℂ)
    (hQ : ∀ k, (q k).Monic) (hD : ∀ k, (q k).natDegree = d)
    (hpD : p.natDegree = d)
    (hCoeff : ∀ j ≤ d, Tendsto (fun k => (q k).coeff j) atTop (𝓝 (p.coeff j)))
    (r : ℕ → Fin d → ℂ) (hr : ∀ k, q k = ∏ i, (X - C (r k i))) :
    ∃ (v : Fin d → ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (r ∘ φ) atTop (𝓝 v) ∧
      p = ∏ i, (X - C (v i)) := by
  obtain ⟨B, hB⟩ := uniform_cauchy_bound q p hQ hD hCoeff
  let S : Set (Fin d → ℂ) := Set.pi Set.univ (fun _ => Metric.closedBall 0 (B : ℝ))
  have hS : IsCompact S := isCompact_univ_pi (fun _ => isCompact_closedBall 0 _)
  have hrS (k : ℕ) : r k ∈ S := by
    intro i _
    have hz : (q k).IsRoot (r k i) := by
      change (q k).eval (r k i) = 0
      rw [hr k, eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp
    rw [Metric.mem_closedBall, dist_zero_right]
    exact_mod_cast (hz.norm_lt_cauchyBound (hQ k).ne_zero).le.trans (hB k)
  obtain ⟨v, _, φ, hφ, hv⟩ := hS.tendsto_subseq hrS
  refine ⟨v, φ, hφ, hv, ?_⟩
  apply Polynomial.funext
  intro z
  have h₁ := (tendsto_eval_of_bounded_degree q p hD hpD hCoeff z).comp hφ.tendsto_atTop
  have h₂ : Tendsto (fun k => ∏ i, (z - r (φ k) i)) atTop (𝓝 (∏ i, (z - v i))) := by
    exact tendsto_finsetProd _ (fun i _ =>
      tendsto_const_nhds.sub (((continuous_apply i).tendsto v).comp hv))
  rw [eval_prod]
  simp only [eval_sub, eval_X, eval_C]
  apply tendsto_nhds_unique h₁
  apply h₂.congr'
  filter_upwards [] with k
  change (∏ i, (z - r (φ k) i)) = (q (φ k)).eval z
  rw [hr (φ k), eval_prod]
  simp only [eval_sub, eval_X, eval_C]

end PolynomialSystems
