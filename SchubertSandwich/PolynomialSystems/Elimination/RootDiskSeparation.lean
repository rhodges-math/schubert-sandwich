import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod

/-! # Disjoint disks around finitely many complex roots -/

namespace PolynomialSystems

open Finset

/-- All disks can be chosen disjoint and small enough that the disks around
nonreal points miss the real axis. -/
theorem exists_rootDisk_radius (S : Finset ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < ε ∧ (∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * r < dist a b) ∧
      ∀ a ∈ S, a.im ≠ 0 → r < |a.im| := by
  classical
  let P := (S ×ˢ S).filter (fun ab => ab.1 ≠ ab.2)
  let A := P.image (fun ab => dist ab.1 ab.2)
  let B := (S.filter (fun a => a.im ≠ 0)).image (fun a => |a.im|)
  let values := insert ε (A ∪ B)
  have hv : values.Nonempty := ⟨ε, mem_insert_self _ _⟩
  let m := values.min' hv
  have hm : 0 < m := by
    change 0 < values.min' hv
    have h := values.min'_mem hv
    rcases mem_insert.mp h with h | h
    · rwa [h]
    · rcases mem_union.mp h with h | h
      · obtain ⟨⟨a, b⟩, hab, hAB⟩ := mem_image.mp h
        rw [← hAB]
        exact dist_pos.mpr (mem_filter.mp hab).2
      · obtain ⟨a, ha, hA⟩ := mem_image.mp h
        rw [← hA]
        exact abs_pos.mpr (mem_filter.mp ha).2
  let r := m / 3
  have hr : 0 < r := div_pos hm (by norm_num)
  have hrm : r < m := by dsimp only [r]; linarith
  have hr2 : 2 * r < m := by dsimp only [r]; linarith
  refine ⟨r, hr, hrm.trans_le (values.min'_le _ (mem_insert_self _ _)), ?_, ?_⟩
  · intro a ha b hb hab
    have h : dist a b ∈ A := mem_image.mpr ⟨(a, b),
      mem_filter.mpr ⟨mem_product.mpr ⟨ha, hb⟩, hab⟩, rfl⟩
    exact hr2.trans_le (values.min'_le _ (mem_insert_of_mem (mem_union_left _ h)))
  · intro a ha hn
    have h : |a.im| ∈ B := mem_image.mpr ⟨a, mem_filter.mpr ⟨ha, hn⟩, rfl⟩
    exact hrm.trans_le (values.min'_le _ (mem_insert_of_mem (mem_union_right _ h)))

/-- A root matching into disjoint disks has a unique matched point in each disk. -/
theorem eq_matchedRoot_of_mem_disk {S T : Finset ℂ} {r : ℝ}
    (hSep : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → 2 * r < dist a b)
    (e : S ≃ T) (hE : ∀ a, dist (e a).val a.val < r)
    (a : S) (b : T) (hB : dist b.val a.val < r) : b = e a := by
  let a' := e.symm b
  have hb' : e a' = b := e.apply_symm_apply b
  suffices he : a' = a by rw [← hb', he]
  apply Subtype.ext
  by_contra h
  have hGap := hSep a'.val a'.property a.val a.property h
  have hDist := hE a'
  rw [hb', dist_comm b.val] at hDist
  have hT := dist_triangle a'.val b.val a.val
  linarith

end PolynomialSystems
