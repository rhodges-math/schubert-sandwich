import SchubertSandwich.PolynomialSystems.Elimination.RootArrayLimits

/-! # A disk without a boundary root preserves the count with multiplicity -/

namespace PolynomialSystems

open Polynomial Filter Topology

variable {d : ℕ}

private theorem roots_product_array (v : Fin d → ℂ) :
    (∏ i, (X - C (v i))).roots = (List.ofFn v : Multiset ℂ) := by
  classical
  rw [roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero (v i))]
  simp only [roots_X_sub_C, Multiset.bind_singleton, Finset.val_univ_fin,
    Multiset.map_coe, List.ofFn_eq_map]

/-- Count the complex roots in the open disk with their multiplicities. -/
noncomputable def rootDiskCount (p : Polynomial ℂ) (center : ℂ) (radius : ℝ) : ℕ :=
  (p.roots.filter fun z => dist z center < radius).card

/-- If no root of the limit is on the boundary of a disk, all sufficiently close
fixed-degree polynomials have the same number of roots in that disk. -/
theorem eventually_rootDiskCount_eq_of_monic (q : ℕ → Polynomial ℂ) (p : Polynomial ℂ)
    (hQ : ∀ k, (q k).Monic) (hD : ∀ k, (q k).natDegree = d)
    (hpD : p.natDegree = d)
    (hCoeff : ∀ j ≤ d, Tendsto (fun k => (q k).coeff j) atTop (𝓝 (p.coeff j)))
    (center : ℂ) (radius : ℝ)
    (hBoundary : ∀ z ∈ p.roots, dist z center ≠ radius) :
    ∀ᶠ k in atTop, rootDiskCount (q k) center radius = rootDiskCount p center radius := by
  by_contra h
  have hFreq : ∃ᶠ k in atTop, rootDiskCount (q k) center radius ≠ rootDiskCount p center radius :=
    by
    simpa only [Filter.Frequently, not_not] using h
  obtain ⟨ψ, hψ, hbad⟩ := extraction_of_frequently_atTop hFreq
  let Q := q ∘ ψ
  choose w _ hprod using fun k : ℕ => exists_monic_root_array (Q k) (hQ (ψ k)) (hD (ψ k))
  obtain ⟨v, φ, _, hv, hp⟩ := exists_monic_root_array_subsequence Q p (fun k => hQ (ψ k))
    (fun k => hD (ψ k)) hpD (fun j hj => (hCoeff j hj).comp hψ.tendsto_atTop) w hprod
  have hvB (i : Fin d) : dist (v i) center ≠ radius := by
    apply hBoundary
    rw [hp, roots_product_array]
    exact List.mem_ofFn.mpr ⟨i, rfl⟩
  have hNear (i : Fin d) :
      ∀ᶠ k in atTop, (dist (w (φ k) i) center < radius) ↔ dist (v i) center < radius := by
    have h : Tendsto (fun k => dist (w (φ k) i) center) atTop (𝓝 (dist (v i) center)) :=
      (((continuous_apply i).tendsto v).comp hv).dist tendsto_const_nhds
    rcases lt_or_gt_of_ne (hvB i) with hi | hi
    · filter_upwards [h.eventually (Iio_mem_nhds hi)] with k hk
      exact ⟨fun _ => hi, fun _ => hk⟩
    · filter_upwards [h.eventually (Ioi_mem_nhds hi)] with k hk
      exact ⟨fun hl => False.elim (lt_asymm hk hl), fun hl => False.elim (lt_asymm hi hl)⟩
  obtain ⟨k, hk⟩ := (eventually_all.mpr hNear).exists
  apply hbad (φ k)
  change rootDiskCount (Q (φ k)) center radius = rootDiskCount p center radius
  rw [rootDiskCount, rootDiskCount, hprod, hp, roots_product_array, roots_product_array]
  rw [Multiset.filter_coe, Multiset.filter_coe, Multiset.coe_card, Multiset.coe_card]
  simp only [List.ofFn_eq_map, ← List.countP_eq_length_filter, List.countP_map]
  apply List.countP_congr
  intro i _
  simpa only [Function.comp_apply, decide_eq_true_eq] using hk i

end PolynomialSystems
