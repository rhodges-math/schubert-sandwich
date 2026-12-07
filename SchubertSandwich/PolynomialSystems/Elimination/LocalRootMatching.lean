import SchubertSandwich.PolynomialSystems.Elimination.StableRootMultiplicity
import Mathlib.Topology.Sequences

/-! # Local matches between the roots of a continuous polynomial family -/

namespace PolynomialSystems

open Polynomial Set Filter Topology

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] {d : ℕ}

/-- The disk count is locally constant at every coefficient-continuity point
where the disk has no boundary root. -/
theorem eventually_rootDiskCount_eq (p : T → Polynomial ℂ)
    (hp : ∀ x, (p x).Monic) (hd : ∀ x, (p x).natDegree = d)
    (t : T) (hc : ∀ j ≤ d, ContinuousAt (fun x => (p x).coeff j) t)
    (center : ℂ) (radius : ℝ)
    (hBoundary : ∀ z ∈ (p t).roots, dist z center ≠ radius) :
    ∀ᶠ x in 𝓝 t, rootDiskCount (p x) center radius = rootDiskCount (p t) center radius := by
  by_contra h
  let bad := {x | rootDiskCount (p x) center radius ≠ rootDiskCount (p t) center radius}
  have hClosure : t ∈ closure bad := by
    apply mem_closure_iff_frequently.mpr
    simpa only [Filter.Frequently, bad, Set.mem_ofPred_eq, not_not] using h
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hClosure
  have hCoeff (j : ℕ) (hj : j ≤ d) :
      Tendsto (fun k => (p (u k)).coeff j) atTop (𝓝 ((p t).coeff j)) :=
    ((hc j hj).tendsto).comp hlim
  have hEq := eventually_rootDiskCount_eq_of_monic (p ∘ u) (p t)
    (fun k => hp (u k)) (fun k => hd (u k)) (hd t) hCoeff center radius hBoundary
  obtain ⟨k, hk⟩ := hEq.exists
  exact hu k hk

private theorem rootDiskCount_pos_iff (p : Polynomial ℂ) (center : ℂ) (radius : ℝ) :
    0 < rootDiskCount p center radius ↔ ∃ z ∈ p.roots, dist z center < radius := by
  classical
  unfold rootDiskCount
  rw [Multiset.card_pos]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero h
    exact ⟨z, (Multiset.mem_filter.mp hz).1, (Multiset.mem_filter.mp hz).2⟩
  · rintro ⟨z, hz, hDist⟩ h
    have he : z ∈ p.roots.filter (fun w => dist w center < radius) :=
      Multiset.mem_filter.mpr ⟨hz, hDist⟩
    rw [h] at he
    exact Multiset.notMem_zero z he

/-- When the number of distinct roots stays fixed, nearby roots are matched
bijectively inside disjoint disks around the roots at the base point. -/
theorem eventually_match_distinct_roots (p : T → Polynomial ℂ)
    (hp : ∀ x, (p x).Monic) (hd : ∀ x, (p x).natDegree = d)
    (t : T) (hc : ∀ j ≤ d, ContinuousAt (fun x => (p x).coeff j) t)
    (hCard : ∀ᶠ x in 𝓝 t, (p x).roots.toFinset.card = (p t).roots.toFinset.card)
    {r : ℝ} (hr : 0 < r)
    (hSep : ∀ a ∈ (p t).roots, ∀ b ∈ (p t).roots, a ≠ b → 2 * r < dist a b) :
    ∀ᶠ x in 𝓝 t, ∃ e : (p t).roots.toFinset ≃ (p x).roots.toFinset,
      ∀ z, dist (e z).val z.val < r := by
  classical
  let C := (p t).roots.toFinset
  have hNear (z : C) : ∀ᶠ x in 𝓝 t, ∃ w ∈ (p x).roots, dist w z.val < r := by
    have hz : z.val ∈ (p t).roots := Multiset.mem_toFinset.mp z.property
    have hBoundary (w : ℂ) (hw : w ∈ (p t).roots) : dist w z.val ≠ r := by
      by_cases he : w = z.val
      · rw [he, dist_self]
        exact hr.ne
      · exact ((by linarith : r < 2 * r).trans (hSep w hw z.val hz he)).ne'
    have hCount := eventually_rootDiskCount_eq p hp hd t hc z.val r hBoundary
    have hPos : 0 < rootDiskCount (p t) z.val r :=
      (rootDiskCount_pos_iff _ _ _).mpr ⟨z.val, hz, by rw [dist_self]; exact hr⟩
    filter_upwards [hCount] with x hx
    apply (rootDiskCount_pos_iff _ _ _).mp
    rwa [hx]
  filter_upwards [eventually_all.mpr hNear, hCard] with x hRoot hx
  choose w hw hdist using hRoot
  let D := (p x).roots.toFinset
  let f : C → D := fun z => ⟨w z, Multiset.mem_toFinset.mpr (hw z)⟩
  have hInj : Function.Injective f := by
    intro z z' he
    apply Subtype.ext
    by_contra hz
    have hzz := hSep z.val (Multiset.mem_toFinset.mp z.property)
      z'.val (Multiset.mem_toFinset.mp z'.property) hz
    have hwEq : w z = w z' := congrArg Subtype.val he
    have h₁ : dist z.val (w z) < r := by simpa only [dist_comm] using hdist z
    have h₂ : dist (w z) z'.val < r := by rw [hwEq]; exact hdist z'
    have hT := dist_triangle z.val (w z) z'.val
    linarith
  have hSize : Fintype.card C = Fintype.card D := by simpa only [Fintype.card_coe, C,
    D] using hx.symm
  have hSurj : Function.Surjective f := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hInj,
    hSize⟩ |>.2
  exact ⟨Equiv.ofBijective f ⟨hInj, hSurj⟩, hdist⟩

end PolynomialSystems
