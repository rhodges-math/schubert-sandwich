import SchubertSandwich.RealAlgebraicSets.Roadmaps.CompactComponentComparison

/-! # Components of a finite connected cover are relatively open -/

namespace RealAlgebraicSets

open Set PolynomialSystems

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- A component of a set with a finite connected cover is relatively
open. If any cover member approaches the component, connectedness
puts that member entirely in the component. -/
theorem IsDefinableComponent.boxOpenWithin_of_finite_cover {ι : Type*} [Fintype ι]
    {A C : Set (Fin n → K)} (hC : IsDefinableComponent A C)
    (cells : ι → Set (Fin n → K)) (hA : A = ⋃ i, cells i)
    (hconn : ∀ i, (cells i).Nonempty → IsDefinablyConnected (cells i)) :
    BoxOpenWithin A C := by
  classical
  intro x hx
  have hcell (i : ι) : cells i ⊆ A := hA.symm ▸ subset_iUnion cells i
  have hclosure (i : ι) (hxcl : x ∈ boxClosure (cells i)) : cells i ⊆ C := by
    have hne : (cells i).Nonempty := by
      obtain ⟨y, hy, _⟩ := hxcl 1 zero_lt_one
      exact ⟨y, hy⟩
    have hD : IsDefinablyConnected (insert x (cells i)) := by
      apply (hconn i hne).of_between_closure (subset_insert _ _)
      intro z hz
      rcases hz with hz | hz
      · exact hz ▸ hxcl
      · exact fun r hr => ⟨z, hz, fun _ => by simpa only [sub_self, abs_zero] using hr⟩
    exact (subset_insert _ _).trans (hC.2.2 _ (insert_subset hx.1 (hcell i)) hD
      ⟨x, hx.2, mem_insert _ _⟩)
  have hradii (i : ι) : ∃ r : K, 0 < r ∧
      ∀ y ∈ cells i, (∀ j, |y j - x j| < r) → y ∈ C := by
    by_cases hc : cells i ⊆ C
    · exact ⟨1, zero_lt_one, fun _ hy _ => hc hy⟩
    · have hn : x ∉ boxClosure (cells i) := mt (hclosure i) hc
      change ¬∀ r > (0 : K), ∃ y ∈ cells i, ∀ j, |y j - x j| < r at hn
      simp only [not_forall] at hn
      obtain ⟨r, hr, hn⟩ := hn
      exact ⟨r, hr, fun y hy hyx => (hn ⟨y, hy, hyx⟩).elim⟩
  choose r hr hnear using hradii
  let radii := insert 1 (Finset.univ.image r)
  have hradii' : radii.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let u := radii.min' hradii'
  have hupos : 0 < u := by
    change 0 < radii.min' hradii'
    rcases Finset.mem_insert.mp (Finset.min'_mem radii hradii') with he | he
    · exact he.symm ▸ zero_lt_one
    · obtain ⟨i, _, he'⟩ := Finset.mem_image.mp he
      exact he' ▸ hr i
  have hur (i : ι) : u ≤ r i := Finset.min'_le radii _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  refine ⟨u, hupos, fun y hy hyx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hA ▸ hy)
  exact hnear i y hi (fun j => (hyx j).trans_le (hur i))

end RealAlgebraicSets
