import SchubertSandwich.RealAlgebraicSets.Roadmaps.CentralCriticalBand

/-! # A central band with slack at the corners of the deformation -/

namespace RealAlgebraicSets

open Set

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

/-- The central infinitesimal band can include a prescribed
smaller radius while keeping its outer bands free of critical heights. -/
theorem exists_clipped_deformed_band (f : K →+* L) (hf : StrictMono f)
    {η : L} (hη : 0 < η) (hηsmall : InfinitesimalOver f η)
    {a b : L} {c : K} (hab : a < b) (hc : f c ∈ Icc a b)
    (critical : Set L) (hfinite : critical.Finite)
    (hlimit : ∀ x ∈ critical, x ∈ Icc a b → InfinitesimalOver f (x - f c)) :
    ∃ r > η, InfinitesimalOver f r ∧
      let left := max a (f c - r)
      let right := min b (f c + r)
      (a ≤ left ∧ left < right ∧ right ≤ b) ∧
      (a < left → Disjoint critical (Icc a left)) ∧
      (right < b → Disjoint critical (Icc right b)) ∧
      Icc left right = {x ∈ Icc a b | |x - f c| ≤ r} := by
  let S := critical ∩ Icc a b
  let T := insert η ((fun x => x - f c) '' S)
  have hT : T.Finite := ((hfinite.subset inter_subset_left).image _).insert _
  have hTsmall (x : L) (hx : x ∈ T) : InfinitesimalOver f x := by
    rcases mem_insert_iff.mp hx with h | hx
    · exact h ▸ hηsmall
    · obtain ⟨y, hy, rfl⟩ := hx
      exact hlimit y hy.1 hy.2
  obtain ⟨r, hr, hrsmall, hTbound⟩ :=
    exists_infinitesimal_radius_of_finite f hf hη hηsmall hT hTsmall
  have hηr : η < r := (abs_of_pos hη) ▸ hTbound η (mem_insert _ _)
  have hS (x : L) (hx : x ∈ S) : f c - r < x ∧ x < f c + r := by
    have hxT : x - f c ∈ T := mem_insert_of_mem _ ⟨x, hx, rfl⟩
    obtain ⟨hlo, hhi⟩ := abs_lt.mp (hTbound _ hxT)
    exact ⟨by linarith, by linarith⟩
  let left := max a (f c - r)
  let right := min b (f c + r)
  have hlr : left < right := by
    dsimp only [left, right]
    exact max_lt (lt_min hab (hc.1.trans_lt (lt_add_of_pos_right _ hr)))
      (lt_min ((sub_lt_self _ hr).trans_le hc.2) (by linarith))
  have hend : a ≤ left ∧ left < right ∧ right ≤ b := ⟨le_max_left _ _, hlr, min_le_left _ _⟩
  refine ⟨r, hηr, hrsmall, hend, ?_, ?_, ?_⟩
  · intro hl
    apply Set.disjoint_left.mpr
    intro x hx hxl
    have h := hS x ⟨hx, hxl.1, hxl.2.trans (hlr.le.trans hend.2.2)⟩
    have he : left = f c - r := by
      dsimp only [left]
      exact max_eq_right (by by_contra! hh; exact hl.ne (max_eq_left hh.le).symm)
    exact (not_le_of_gt h.1) (he ▸ hxl.2)
  · intro hu
    apply Set.disjoint_left.mpr
    intro x hx hxr
    have h := hS x ⟨hx, hend.1.trans (hlr.le.trans hxr.1), hxr.2⟩
    have he : right = f c + r := by
      dsimp only [right]
      exact min_eq_right (by by_contra! hh; exact hu.ne (min_eq_left hh.le))
    exact (not_le_of_gt h.2) (he ▸ hxr.1)
  · ext x
    change x ∈ Icc left right ↔ x ∈ Icc a b ∧ |x - f c| ≤ r
    simp only [mem_Icc, left, right, max_le_iff, le_min_iff, abs_le]
    constructor
    · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩
      exact ⟨⟨h₁, h₃⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h₁, h₃⟩, h₂, h₄⟩
      exact ⟨⟨h₁, by linarith⟩, ⟨h₃, by linarith⟩⟩

end RealAlgebraicSets
