import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card

/-! # Picking an algebraic coefficient by its root order -/
namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K] [LinearOrder K]

/-- The number of distinct roots strictly below the selected value. -/
noncomputable def rootsBelow (p : Polynomial K) (x : K) : ℕ :=
  (p.roots.toFinset.filter fun y => y < x).card

/-- Root order and the number of roots below agree strictly on the roots. -/
theorem rootsBelow_strictMonoOn {p : Polynomial K} (hp : p ≠ 0) :
    StrictMonoOn (rootsBelow p) {x | p.IsRoot x} := by
  classical
  intro x hx y _ hxy
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨?_, ?_⟩
  · intro t ht
    obtain ⟨hmem, htx⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hmem, htx.trans hxy⟩
  · intro he
    have hmem : x ∈ p.roots.toFinset.filter (fun t => t < y) :=
      Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx), hxy⟩
    have hlt := (Finset.mem_filter.mp (he.symm ▸ hmem)).2
    exact lt_irrefl x hlt

/-- A first-order finite enumeration of the roots below a point
is equivalent to the ordinal equation. -/
theorem rootsBelow_eq_iff_exists_enumeration {p : Polynomial K} (hp : p ≠ 0) (x : K) (r : ℕ) :
    rootsBelow p x = r ↔ ∃ a : Fin r → K, Function.Injective a ∧
      (∀ i, p.IsRoot (a i) ∧ a i < x) ∧ ∀ t, p.IsRoot t → t < x → ∃ i, a i = t := by
  classical
  let S := p.roots.toFinset.filter (fun t => t < x)
  have hmem (t : K) : t ∈ S ↔ p.IsRoot t ∧ t < x := by
    simp only [S, Finset.mem_filter, Multiset.mem_toFinset, mem_roots hp]
  constructor
  · intro h
    have hc : Fintype.card S = r := (Fintype.card_coe S).trans h
    let e : Fin r ≃ S :=
      (Equiv.cast (congrArg Fin hc.symm)).trans (Fintype.equivFin S).symm
    refine ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective,
      fun i => (hmem _).mp (e i).property, fun t ht ht' => ?_⟩
    exact ⟨e.symm ⟨t, (hmem t).mpr ⟨ht, ht'⟩⟩,
      congrArg Subtype.val (e.apply_symm_apply ⟨t, (hmem t).mpr ⟨ht, ht'⟩⟩)⟩
  · rintro ⟨a, ha, hroot, hsurj⟩
    let b (i : Fin r) : S := ⟨a i, (hmem _).mpr (hroot i)⟩
    have hbij : Function.Bijective b := by
      refine ⟨fun i j hij => ha (congrArg Subtype.val hij), fun t => ?_⟩
      obtain ⟨i, hi⟩ := hsurj t ((hmem t).mp t.property).1 ((hmem t).mp t.property).2
      exact ⟨i, Subtype.ext hi⟩
    have he := Fintype.card_congr (Equiv.ofBijective b hbij)
    simpa [rootsBelow, S] using he.symm

end PolynomialSystems
