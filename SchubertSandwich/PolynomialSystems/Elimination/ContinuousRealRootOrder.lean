import SchubertSandwich.PolynomialSystems.Elimination.RealRootDiskMatching
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Data.Finset.Sort

/-! # Continuous ordered real roots on a connected coefficient stratum -/

namespace PolynomialSystems

open Polynomial Filter Topology Set

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] {d : ℕ}

private theorem eventually_ordered_real_root_matches (p : T → Polynomial ℝ)
    (hp : ∀ x, (p x).Monic) (hd : ∀ x, (p x).natDegree = d)
    (hc : ∀ j ≤ d, Continuous (fun x => (p x).coeff j))
    (t : T) (hCard : ∀ᶠ x in 𝓝 t, ((p x).map Complex.ofRealHom).roots.toFinset.card =
      ((p t).map Complex.ofRealHom).roots.toFinset.card)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x in 𝓝 t, ∃ e : (p t).roots.toFinset ≃ (p x).roots.toFinset,
      StrictMono e ∧ ∀ a, dist (e a).val a.val < ε := by
  let Q := fun s => (p s).map Complex.ofRealHom
  let S := (Q t).roots.toFinset
  obtain ⟨r, hr, hrε, hSep, hSmall⟩ := exists_rootDisk_radius S hε
  have hQM (s : T) : (Q s).Monic := (hp s).map Complex.ofRealHom
  have hQD (s : T) : (Q s).natDegree = d := by
    rw [show Q s = (p s).map Complex.ofRealHom from rfl, natDegree_map_eq_of_injective
      Complex.ofReal_injective, hd]
  have hQC (j : ℕ) (hj : j ≤ d) : ContinuousAt (fun s => (Q s).coeff j) t := by
    simp only [Q, Polynomial.coeff_map, Complex.ofRealHom_eq_coe]
    exact Complex.continuous_ofReal.continuousAt.comp (hc j hj).continuousAt
  have hC := eventually_match_distinct_roots Q hQM hQD t hQC hCard hr
    (fun a ha b hb hab => hSep a (Multiset.mem_toFinset.mpr ha) b (Multiset.mem_toFinset.mpr hb)
      hab)
  filter_upwards [hC] with x hx
  obtain ⟨m, hm⟩ := hx
  obtain ⟨e, he⟩ := exists_real_match_of_complex_match (hp t).ne_zero (hp x).ne_zero hSep hSmall m
    hm
  refine ⟨e, ?_, fun a => (he a).trans hrε⟩
  intro a b hab
  have hab' : a.val < b.val := hab
  let a' := (realRootSubsetEquiv (hp t).ne_zero a).val
  let b' := (realRootSubsetEquiv (hp t).ne_zero b).val
  have hsep := hSep a'.val a'.property b'.val b'.property
    (fun h => hab'.ne (Complex.ofReal_injective h))
  change 2 * r < dist (a.val : ℂ) (b.val : ℂ) at hsep
  rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab'.le),
    neg_sub] at hsep
  have h₁ := he a
  have h₂ := he b
  rw [Real.dist_eq, abs_lt] at h₁ h₂
  change (e a).val < (e b).val
  linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- The real roots can be enumerated by continuous ordered functions on a
connected stratum of fixed complex root count and degree. -/
theorem exists_continuous_real_root_order [PreconnectedSpace T] (p : T → Polynomial ℝ)
    (hp : ∀ x, (p x).Monic) (hd : ∀ x, (p x).natDegree = d)
    (hc : ∀ j ≤ d, Continuous (fun x => (p x).coeff j))
    (hC : ∀ x y, ((p x).map Complex.ofRealHom).roots.toFinset.card =
      ((p y).map Complex.ofRealHom).roots.toFinset.card) (t₀ : T) :
    ∃ (N : ℕ) (roots : T → Fin N → ℝ),
      (∀ i, Continuous fun x => roots x i) ∧
      (∀ x, StrictMono (roots x)) ∧
      ∀ x y, (p x).IsRoot y ↔ ∃ i, roots x i = y := by
  let N := (p t₀).roots.toFinset.card
  let degree := fun x => (p x).roots.toFinset.card
  have hOrder (t : T) (ε : ℝ) (hε : 0 < ε) := eventually_ordered_real_root_matches
    p hp hd hc t (Eventually.of_forall (fun x => hC x t)) ε hε
  have hLocal : IsLocallyConstant degree := (IsLocallyConstant.iff_eventually_eq _).mpr fun t => by
    filter_upwards [hOrder t 1 zero_lt_one] with x hx
    obtain ⟨e, _, _⟩ := hx
    simpa only [degree, Fintype.card_coe] using (Fintype.card_congr e).symm
  have hN (x : T) : (p x).roots.toFinset.card = N :=
    hLocal.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ t₀)
  let index := fun x => (p x).roots.toFinset.orderIsoOfFin (hN x)
  let r : T → Fin N → ℝ := fun x i => (index x i).val
  refine ⟨N, r, fun i => ?_, fun t => (index t).strictMono, fun t y => ?_⟩
  · apply continuous_iff_continuousAt.mpr
    intro t
    apply Metric.continuousAt_iff'.mpr
    intro ε hε
    filter_upwards [hOrder t ε hε] with x hx
    obtain ⟨e, hE, he⟩ := hx
    let E := (index t).toEquiv.trans (e.trans (index x).symm.toEquiv)
    have hs : StrictMono E := (index x).symm.strictMono.comp (hE.comp (index t).strictMono)
    have hId : (E : Fin N → Fin N) = id :=
      (hs.range_inj_of_wellFoundedLT strictMono_id).mp (by rw [E.surjective.range_eq, range_id])
    have hIndex : e (index t i) = index x i := by
      apply (index x).symm.injective
      change E i = _
      rw [hId, id, (index x).symm_apply_apply]
    simpa only [r, hIndex] using he (index t i)
  · have hMem : (p t).IsRoot y ↔ y ∈ (p t).roots.toFinset :=
      ((mem_roots (hp t).ne_zero).symm.trans Multiset.mem_toFinset.symm)
    constructor
    · intro h
      let a : (p t).roots.toFinset := ⟨y, hMem.mp h⟩
      exact ⟨(index t).symm a, congrArg Subtype.val ((index t).apply_symm_apply a)⟩
    · rintro ⟨i, rfl⟩
      exact hMem.mpr (index t i).property

end PolynomialSystems
