import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Order

/-! # Coordinate intervals cut out by a row slab

A slab records exact row bounds, one pivot and an ambient coordinate radius. Fixing all
nonpivot coordinates leaves an explicit interval obtained by rational division. Ordering
the two endpoints handles either sign of the pivot coefficient.
-/

open Matrix Set
open scoped BigOperators

namespace CubeCovers

/-- A row slab with one distinguished coordinate and an ambient coordinate-box radius. -/
structure DiscrepancySlab (𝕜 : Type*) (d : ℕ) where
  /-- The linear functional on the displacement from the center. -/
  row : Fin d → 𝕜
  /-- The inclusive lower bound on the row value. -/
  lower : 𝕜
  /-- The inclusive upper bound on the row value. -/
  upper : 𝕜
  /-- The coordinate isolated when solving the row bounds. -/
  pivot : Fin d
  /-- The common coordinate radius of the ambient box. -/
  radius : 𝕜

/-- A pivot is the first coordinate attaining the largest absolute row entry. -/
def IsFirstAbsMax {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜] {d : ℕ}
    (v : Fin d → 𝕜) (j : Fin d) : Prop :=
  (∀ i, |v i| ≤ |v j|) ∧ ∀ k, (∀ i, |v i| ≤ |v k|) → j ≤ k

/-- Every nonempty finite row has a unique first maximal absolute coordinate. -/
theorem exists_unique_firstAbsMax {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    {d : ℕ} (hd : 0 < d) (v : Fin d → 𝕜) : ∃! j, IsFirstAbsMax v j := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |v i|)
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  let s := Finset.univ.filter fun j => ∀ i, |v i| ≤ |v j|
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, fun i => hj i (Finset.mem_univ _)⟩⟩
  have hmem := Finset.mem_filter.mp (Finset.min'_mem s hs)
  have hfirst : IsFirstAbsMax v (s.min' hs) := by
    refine ⟨hmem.2, ?_⟩
    intro k hk
    exact Finset.min'_le s k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩)
  refine ⟨s.min' hs, hfirst, ?_⟩
  intro k hk
  exact le_antisymm (hk.2 _ hfirst.1) (hfirst.2 _ hk.1)

/-- A maximal absolute entry of a nonzero row cannot vanish. -/
theorem IsFirstAbsMax.ne_zero {𝕜 : Type*} [Ring 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] {d : ℕ}
    {v : Fin d → 𝕜} {j : Fin d} (hj : IsFirstAbsMax v j) (hv : v ≠ 0) : v j ≠ 0 := by
  intro hz
  apply hv
  funext i
  exact abs_eq_zero.mp (le_antisymm (by simpa only [hz, abs_zero] using hj.1 i)
    (abs_nonneg _))

namespace DiscrepancySlab

variable {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] {d : ℕ}

/-- The contribution of all fixed, nonpivot coordinates to the row functional. -/
def offPivot (S : DiscrepancySlab 𝕜 d) (f x : Fin d → 𝕜) : 𝕜 :=
  ∑ i ∈ Finset.univ.erase S.pivot, S.row i * (x i - f i)

/-- The lower endpoint after solving the slab inequality for the pivot coordinate. -/
def pivotLower (S : DiscrepancySlab 𝕜 d) (f x : Fin d → 𝕜) : 𝕜 :=
  min (f S.pivot + (S.lower - S.offPivot f x) / S.row S.pivot)
    (f S.pivot + (S.upper - S.offPivot f x) / S.row S.pivot)

/-- The upper endpoint after solving the slab inequality for the pivot coordinate. -/
def pivotUpper (S : DiscrepancySlab 𝕜 d) (f x : Fin d → 𝕜) : 𝕜 :=
  max (f S.pivot + (S.lower - S.offPivot f x) / S.row S.pivot)
    (f S.pivot + (S.upper - S.offPivot f x) / S.row S.pivot)

/-- Membership in the row slab, together with its ambient coordinate box. -/
def region (S : DiscrepancySlab 𝕜 d) (f : Fin d → 𝕜) : Set (Fin d → 𝕜) :=
  {x | (∀ i, |x i - f i| ≤ S.radius) ∧
    S.lower ≤ S.row ⬝ᵥ (x - f) ∧ S.row ⬝ᵥ (x - f) ≤ S.upper}

omit [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] in
/-- Splitting off the pivot gives the exact affine expression solved by the interval. -/
theorem dotProduct_eq_pivot_add (S : DiscrepancySlab 𝕜 d) (f x : Fin d → 𝕜) :
    S.row ⬝ᵥ (x - f) = S.row S.pivot * (x S.pivot - f S.pivot) + S.offPivot f x := by
  exact (Finset.add_sum_erase Finset.univ
    (fun i => S.row i * (x i - f i)) (Finset.mem_univ S.pivot)).symm

/-- Slab membership is exactly the computed pivot interval once the other coordinates are fixed. -/
theorem mem_pivotInterval_iff (S : DiscrepancySlab 𝕜 d) (f x : Fin d → 𝕜)
    (horder : S.lower ≤ S.upper) (hp : S.row S.pivot ≠ 0) :
    x S.pivot ∈ Icc (S.pivotLower f x) (S.pivotUpper f x) ↔
      S.lower ≤ S.row ⬝ᵥ (x - f) ∧ S.row ⬝ᵥ (x - f) ≤ S.upper := by
  rw [dotProduct_eq_pivot_add]
  unfold pivotLower pivotUpper
  rcases hp.lt_or_gt with hc | hc
  · have hend : (S.upper - S.offPivot f x) / S.row S.pivot ≤
        (S.lower - S.offPivot f x) / S.row S.pivot := by
      exact (div_le_div_right_of_neg hc).2 (sub_le_sub_right horder _)
    rw [min_eq_right (add_le_add le_rfl hend), max_eq_left (add_le_add le_rfl hend)]
    change (_ ≤ _ ∧ _ ≤ _) ↔ _
    constructor
    · rintro ⟨hl, hu⟩
      have hl' : (S.upper - S.offPivot f x) / S.row S.pivot ≤
          x S.pivot - f S.pivot := by linarith
      have hu' : x S.pivot - f S.pivot ≤
          (S.lower - S.offPivot f x) / S.row S.pivot := by linarith
      have h1 := (div_le_iff_of_neg hc).mp hl'
      have h2 := (le_div_iff_of_neg hc).mp hu'
      constructor <;> nlinarith
    · rintro ⟨hl, hu⟩
      have hl' := (div_le_iff_of_neg hc).mpr (show
        (x S.pivot - f S.pivot) * S.row S.pivot ≤ S.upper - S.offPivot f x by nlinarith)
      have hu' := (le_div_iff_of_neg hc).mpr (show
        S.lower - S.offPivot f x ≤ (x S.pivot - f S.pivot) * S.row S.pivot by nlinarith)
      constructor <;> linarith
  · have hend : (S.lower - S.offPivot f x) / S.row S.pivot ≤
        (S.upper - S.offPivot f x) / S.row S.pivot :=
      (div_le_div_iff_of_pos_right hc).2 (sub_le_sub_right horder _)
    rw [min_eq_left (add_le_add le_rfl hend), max_eq_right (add_le_add le_rfl hend)]
    change (_ ≤ _ ∧ _ ≤ _) ↔ _
    constructor
    · rintro ⟨hl, hu⟩
      have hl' : (S.lower - S.offPivot f x) / S.row S.pivot ≤
          x S.pivot - f S.pivot := by linarith
      have hu' : x S.pivot - f S.pivot ≤
          (S.upper - S.offPivot f x) / S.row S.pivot := by linarith
      have h1 := (div_le_iff₀ hc).mp hl'
      have h2 := (le_div_iff₀ hc).mp hu'
      constructor <;> nlinarith
    · rintro ⟨hl, hu⟩
      have hl' := (div_le_iff₀ hc).mpr (show
        S.lower - S.offPivot f x ≤ (x S.pivot - f S.pivot) * S.row S.pivot by nlinarith)
      have hu' := (le_div_iff₀ hc).mpr (show
        (x S.pivot - f S.pivot) * S.row S.pivot ≤ S.upper - S.offPivot f x by nlinarith)
      constructor <;> linarith

/-- The exact pivot-interval width is the row interval width divided by the pivot magnitude. -/
theorem pivot_width (S : DiscrepancySlab 𝕜 d) (f x : Fin d → 𝕜)
    (horder : S.lower ≤ S.upper) :
    S.pivotUpper f x - S.pivotLower f x = (S.upper - S.lower) / |S.row S.pivot| := by
  unfold pivotLower pivotUpper
  rw [max_sub_min_eq_abs, add_sub_add_left_eq_sub, ← sub_div]
  have hdiff : S.upper - S.offPivot f x - (S.lower - S.offPivot f x) =
      S.upper - S.lower := by ring
  rw [hdiff, abs_div, abs_of_nonneg (sub_nonneg.mpr horder)]

/-- Every slab point satisfies its coordinate intervals and the exact pivot interval. -/
theorem mem_region_iff (S : DiscrepancySlab 𝕜 d) (f x : Fin d → 𝕜)
    (horder : S.lower ≤ S.upper) (hp : S.row S.pivot ≠ 0) :
    x ∈ S.region f ↔
      (∀ i, x i ∈ Icc (f i - S.radius) (f i + S.radius)) ∧
      x S.pivot ∈ Icc (S.pivotLower f x) (S.pivotUpper f x) := by
  rw [region, Set.mem_ofPred_eq, mem_pivotInterval_iff S f x horder hp]
  apply and_congr_left
  intro _
  apply forall_congr'
  intro i
  rw [abs_le]
  change (_ ≤ _ ∧ _ ≤ _) ↔ (_ ≤ _ ∧ _ ≤ _)
  constructor <;> rintro ⟨hl, hu⟩ <;> constructor <;> linarith

end DiscrepancySlab
end CubeCovers
