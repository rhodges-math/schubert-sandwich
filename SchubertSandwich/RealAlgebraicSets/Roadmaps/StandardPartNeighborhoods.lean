import SchubertSandwich.RealAlgebraicSets.Roadmaps.InfinitesimalBounds
import Mathlib.Order.Bounds.Basic

/-! # Standard-part membership from arbitrarily small neighborhoods -/
namespace RealAlgebraicSets

open Set

variable {K L ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [Field L] [LinearOrder L] [IsStrictOrderedRing L]

/-- The old-field points infinitesimally close to a vector in the given set. -/
def standardPartImage (f : K →+* L) (S : Set (ι → L)) : Set (ι → K) :=
  {x | ∃ z ∈ S, ∀ i, InfinitesimalOver f (z i - f (x i))}

/-- Positive radii whose coordinate boxes meet the set. -/
def radiiMeeting (f : K →+* L) (S : Set (ι → L)) (x : ι → K) : Set L :=
  {r | 0 < r ∧ ∃ z ∈ S, ∀ i, |z i - f (x i)| < r}

/-- If the distance radii have an infimum, meeting every old positive-radius
box forces a single point infinitesimally close to its center. -/
theorem mem_standardPartImage_iff_old_radii
    (f : K →+* L) (hf : StrictMono f) {η : L} (hη : 0 < η) (hηsmall : InfinitesimalOver f η)
    (S : Set (ι → L)) (x : ι → K)
    (hglb : (radiiMeeting f S x).Nonempty → ∃ l, IsGLB (radiiMeeting f S x) l) :
    x ∈ standardPartImage f S ↔ ∀ ε : K, 0 < ε → f ε ∈ radiiMeeting f S x := by
  constructor
  · rintro ⟨z, hz, hsmall⟩ ε hε
    have hε' : 0 < f ε := by simpa using hf hε
    exact ⟨hε', z, hz, fun i => hsmall i ε hε⟩
  intro h
  obtain ⟨l, hmin, hmax⟩ := hglb ⟨f 1, h 1 zero_lt_one⟩
  have hl : 0 ≤ l := hmax (fun r hr => hr.1.le)
  have hlsmall : InfinitesimalOver f l := by
    intro ε hε
    rw [abs_of_nonneg hl]
    have hρ := h (ε / 2) (half_pos hε)
    exact (hmin hρ).trans_lt (hf (half_lt_self hε))
  have harr : ∃ r ∈ radiiMeeting f S x, r < l + η := by
    by_contra! hnone
    exact (not_le_of_gt (lt_add_of_pos_right l hη)) (hmax hnone)
  obtain ⟨r, hr, hrl⟩ := harr
  obtain ⟨_, z, hz, hball⟩ := hr
  have htotal := hlsmall.add hηsmall
  refine ⟨z, hz, fun i ε hε => ?_⟩
  exact ((hball i).trans hrl).trans_le ((le_abs_self _).trans (htotal ε hε).le)

end RealAlgebraicSets
