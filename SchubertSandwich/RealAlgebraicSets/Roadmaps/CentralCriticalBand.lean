import SchubertSandwich.RealAlgebraicSets.Roadmaps.InfinitesimalBounds
import Mathlib.Data.Finset.Max

/-! # A common infinitesimal band around a critical height -/

namespace RealAlgebraicSets

open Set

variable {K L : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

/-- Finitely many infinitesimal critical-height shifts are strictly
inside one positive band whose width is still infinitesimal. -/
theorem exists_infinitesimal_radius_of_finite (f : K →+* L) (hf : StrictMono f)
    {η : L} (hη : 0 < η) (hηsmall : InfinitesimalOver f η) {S : Set L} (hS : S.Finite)
    (hsmall : ∀ x ∈ S, InfinitesimalOver f x) :
    ∃ r > 0, InfinitesimalOver f r ∧ ∀ x ∈ S, |x| < r := by
  classical
  let values := insert 0 (hS.toFinset.image abs)
  have hvalues : values.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
  let m := values.max' hvalues
  have hm : 0 ≤ m := values.le_max' _ (Finset.mem_insert_self _ _)
  have hmsmall : InfinitesimalOver f m := by
    change InfinitesimalOver f (values.max' hvalues)
    rcases Finset.mem_insert.mp (values.max'_mem hvalues) with h | h
    · rw [h]
      intro t ht
      simpa only [map_zero, abs_zero] using hf ht
    · obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
      rw [← he]
      intro t ht
      simpa only [abs_abs] using hsmall x (hS.mem_toFinset.mp hx) t ht
  refine ⟨m + η, add_pos_of_nonneg_of_pos hm hη, hmsmall.add hηsmall, fun x hx => ?_⟩
  have hmem : |x| ∈ values := Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem abs (hS.mem_toFinset.mpr hx))
  exact (values.le_max' _ hmem).trans_lt (lt_add_of_pos_right _ hη)

end RealAlgebraicSets
