import SchubertSandwich.Paper.ConditionalBox.ChartNormals
import SchubertSandwich.Paper.ConditionalTargetIntervals

/-! # Compact interval data and the projected union -/

namespace Sandwich

open Set

private theorem mem_centered_iff {center radius x : ℝ} (h : 0 ≤ radius) :
    x ∈ Icc (center - radius) (center + radius) ↔
      ∃ u : ℝ, |u| ≤ 1 ∧ x = center + radius * u := by
  constructor
  · intro hx
    rcases h.eq_or_lt with he | hpos
    · refine ⟨0, by simp, ?_⟩
      rw [← he]
      linarith [hx.1, hx.2]
    · refine ⟨(x - center) / radius, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
      · exact (le_div_iff₀ hpos).mpr (by linarith [hx.1])
      · exact (div_le_iff₀ hpos).mpr (by linarith [hx.2])
      · rw [mul_comm radius, div_mul_cancel₀ _ hpos.ne']
        ring
  · rintro ⟨u, hu, rfl⟩
    have hu' := abs_le.mp hu
    have hlo := mul_le_mul_of_nonneg_left hu'.1 h
    have hhi := mul_le_mul_of_nonneg_left hu'.2 h
    exact ⟨by linarith, by linarith⟩

/-- The affine coordinate of (6.17) parametrizes the entire compact interval. -/
theorem targetInterval_coordinate {a b x : ℝ} (hab : a ≤ b) :
    x ∈ Icc a b ↔ ∃ u ∈ Icc (-1 : ℝ) 1,
      x = a + (1 / 2 : ℝ) * (1 + u) * (b - a) := by
  have h := mem_centered_iff (center := (a + b) / 2) (x := x)
    (show 0 ≤ (b - a) / 2 by linarith)
  have ha : (a + b) / 2 - (b - a) / 2 = a := by ring
  have hb : (a + b) / 2 + (b - a) / 2 = b := by ring
  rw [ha, hb] at h
  rw [h]
  apply exists_congr
  intro u
  rw [abs_le]
  have he : (a + b) / 2 + (b - a) / 2 * u = a + (1 / 2 : ℝ) * (1 + u) * (b - a) := by ring
  rw [he]
  rfl

/-- A chart point and its normal meet the bin and nonpivot interval constraints. -/
def TargetSlab.admissiblePair {n : ℕ} (box : TargetSlab (2 * (n * n))) (c : TargetChart n)
    [DecidableEq c.Free] (f : (c.Free → ℝ) → Fin (2 * (n * n)) → ℝ)
    (τ : ℝ) (x : c.Free → ℝ) (η : Fin (2 * (n * n)) → ℝ) : Prop :=
  x ∈ c.domain ∧ c.AdmissibleNormal f x τ η ∧
    (∀ i, |η i| ∈ Icc (box.lower i) (box.upper i)) ∧
    ∀ i ≠ box.pivot, f x i ∈ Icc (box.center i - box.halfWidth i) (box.center i + box.halfWidth i)

/-- The union of the pivot intervals over all chart points with admissible normals. -/
def TargetSlab.admissibleProjection {n : ℕ} (box : TargetSlab (2 * (n * n)))
    (c : TargetChart n) [DecidableEq c.Free] (f : (c.Free → ℝ) → Fin (2 * (n * n)) → ℝ)
    (τ : ℝ) : Set ℝ :=
  ⋃ p : {p : (c.Free → ℝ) × (Fin (2 * (n * n)) → ℝ) //
      box.admissiblePair c f τ p.1 p.2},
    Icc (f p.val.1 box.pivot - τ) (f p.val.1 box.pivot + τ)

/-- The projected interval union is exactly the image with normalized offsets. -/
theorem TargetSlab.mem_admissibleProjection {n : ℕ} {box : TargetSlab (2 * (n * n))}
    (hbox : box.Valid) (c : TargetChart n) [DecidableEq c.Free]
    (f : (c.Free → ℝ) → Fin (2 * (n * n)) → ℝ) {τ y : ℝ} (hτ : 0 ≤ τ) :
    y ∈ box.admissibleProjection c f τ ↔
      ∃ x ∈ c.domain, ∃ η, c.AdmissibleNormal f x τ η ∧
        (∀ i, box.lower i ≤ |η i| ∧ |η i| ≤ box.upper i) ∧
        ∃ offset : Fin (2 * (n * n)) → ℝ, (∀ i, |offset i| ≤ 1) ∧
          (∀ i ≠ box.pivot, f x i = box.center i + box.halfWidth i * offset i) ∧
          y = f x box.pivot + τ * offset box.pivot := by
  classical
  constructor
  · intro hy
    obtain ⟨⟨⟨x, η⟩, hx, hn, hM, hI⟩, hp⟩ := mem_iUnion.mp hy
    obtain ⟨u, hu, hy⟩ := (mem_centered_iff hτ).mp hp
    have hOther (i : {i // i ≠ box.pivot}) : ∃ v : ℝ, |v| ≤ 1 ∧
        f x i.val = box.center i.val + box.halfWidth i.val * v :=
      (mem_centered_iff (hbox.1 i.val).1).mp (hI i.val i.property)
    choose v hv hEq using hOther
    let offset i := if hi : i = box.pivot then u else v ⟨i, hi⟩
    refine ⟨x, hx, η, hn, hM, offset, ?_, ?_, ?_⟩
    · intro i
      by_cases hi : i = box.pivot
      · simpa only [offset, dite_eq_left hi] using hu
      · simpa only [offset, dite_eq_right hi] using hv ⟨i, hi⟩
    · intro i hi
      simpa only [offset, dite_eq_right hi] using hEq ⟨i, hi⟩
    · simpa only [offset, dite_eq_left rfl] using hy
  · rintro ⟨x, hx, η, hn, hM, offset, hOff, hI, hy⟩
    have hPair : box.admissiblePair c f τ x η := ⟨hx, hn, hM, fun i hi =>
      (mem_centered_iff (hbox.1 i).1).2 ⟨offset i, hOff i, hI i hi⟩⟩
    exact mem_iUnion.mpr ⟨⟨(x, η), hPair⟩, (mem_centered_iff hτ).2 ⟨_, hOff _, hy⟩⟩

end Sandwich
