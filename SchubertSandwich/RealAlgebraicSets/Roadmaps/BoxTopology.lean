import Mathlib.Topology.Order.Basic
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableStandardParts

/-! # Coordinate boxes in the finite product order topology -/

namespace RealAlgebraicSets

open Set

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

private theorem exists_smaller_positive_radius (ρ : Fin n → K) (hρ : ∀ i, 0 < ρ i) :
    ∃ r > 0, ∀ i, r ≤ ρ i := by
  classical
  let s := insert 1 (Finset.univ.image ρ)
  have hs : s.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let r := s.min' hs
  have hr : 0 < r := by
    change 0 < s.min' hs
    rcases Finset.mem_insert.mp (s.min'_mem hs) with h | h
    · exact h.symm ▸ zero_lt_one
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      exact hi ▸ hρ i
  exact ⟨r, hr, fun i => s.min'_le _ (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem ρ (Finset.mem_univ i)))⟩

/-- A neighborhood in the finite product topology contains a coordinate box. -/
theorem exists_box_subset_of_isOpen [TopologicalSpace K] [OrderTopology K]
    {U : Set (Fin n → K)} (hU : IsOpen U) {x : Fin n → K} (hxU : x ∈ U) :
    ∃ r > 0, ∀ y : Fin n → K, (∀ i, |y i - x i| < r) → y ∈ U := by
  obtain ⟨u, hu, hsub⟩ := isOpen_pi_iff'.mp hU x hxU
  choose a b hab hUab using fun i => mem_nhds_iff_exists_Ioo_subset.mp ((hu i).1.mem_nhds (hu i).2)
  let ρ (i : Fin n) := min (x i - a i) (b i - x i)
  have hρ (i : Fin n) : 0 < ρ i := lt_min (sub_pos.mpr (hab i).1) (sub_pos.mpr (hab i).2)
  obtain ⟨r, hr, hbound⟩ := exists_smaller_positive_radius ρ hρ
  refine ⟨r, hr, fun y hnear => hsub fun i _ => hUab i ?_⟩
  have h := abs_lt.mp ((hnear i).trans_le (hbound i))
  have hl : ρ i ≤ x i - a i := min_le_left _ _
  have hh : ρ i ≤ b i - x i := min_le_right _ _
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A point approached by points in every positive coordinate box is
in the closure for the finite product of the order topologies. -/
theorem boxClosure_subset_closure [TopologicalSpace K] [OrderTopology K]
    (A : Set (Fin n → K)) : boxClosure A ⊆ closure A := by
  intro x hx
  rw [mem_closure_iff]
  intro U hU hxU
  obtain ⟨r, hr, hsub⟩ := exists_box_subset_of_isOpen hU hxU
  obtain ⟨y, hy, hnear⟩ := hx r hr
  exact ⟨y, hsub y hnear, hy⟩

/-- Coordinate-box closure equals closure in the finite product order topology. -/
theorem boxClosure_eq_closure [TopologicalSpace K] [OrderTopology K] (A : Set (Fin n → K)) :
    boxClosure A = closure A := by
  apply subset_antisymm (boxClosure_subset_closure A)
  intro x hx r hr
  let U : Set (Fin n → K) := Set.univ.pi fun i => Ioo (x i - r) (x i + r)
  have hU : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo
  have hxU : x ∈ U := fun i _ => ⟨sub_lt_self _ hr, lt_add_of_pos_right _ hr⟩
  obtain ⟨y, hyU, hy⟩ := mem_closure_iff.mp hx U hU hxU
  refine ⟨y, hy, fun i => ?_⟩
  have h := hyU i (mem_univ i)
  exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩

end RealAlgebraicSets
