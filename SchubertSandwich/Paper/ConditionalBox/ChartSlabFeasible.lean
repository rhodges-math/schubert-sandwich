import SchubertSandwich.Paper.ConditionalBox.ChartSlabRows
import SchubertSandwich.Paper.ConditionalBox.SlabConstraintRead

/-! # The feasible box triples in free chart coordinates -/

noncomputable section

namespace Sandwich

open Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- Read just the free chart coordinates of a box tuple. -/
def TargetChart.slabFreePoint {n : ℕ} (c : TargetChart n) (z : BoxSlabCoordinates d[n] → ℝ) :
    c.Free → ℝ :=
  fun j => slabBoxPoint z j.val

private theorem slabBoxCoordinateValid_iff {n : ℕ} (i : Fin d[n]) (a : ℝ) :
    slabBoxCoordinateValid (TargetChart.slabRadial i) a ↔
      a ∈ Set.Icc (if i.val < n * (n - 1) then 0 else -1) 1 := by
  by_cases hi : i.val < n * (n - 1) <;>
    simp [TargetChart.slabRadial, slabBoxCoordinateValid, hi]

/-- A feasible tuple is the coordinate extension of an admissible chart
normal, its bin bounds, and the affine constraints at every nonpivot index. -/
theorem TargetChart.slabBoxFeasible_iff {n : ℕ} (c : TargetChart n) [DecidableEq c.Free]
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (box : TargetSlab d[n]) (τ : ℝ) (z : BoxSlabCoordinates d[n] → ℝ) :
    z ∈ slabBoxFeasible (targetBoxMap c.negative u v w bal) box
        TargetChart.slabRadial c.slabFace τ ↔
      let x := c.slabFreePoint z
      let η := slabBoxNormal z
      let offset := slabBoxOffset z
      c.coordinate x = slabBoxPoint z ∧ x ∈ c.domain ∧
        c.AdmissibleNormal (c.map u v w bal) x τ η ∧
        (∀ i, box.lower i ≤ |η i| ∧ |η i| ≤ box.upper i) ∧
        (∀ i, |offset i| ≤ 1) ∧
        ∀ i ≠ box.pivot, c.map u v w bal x i = box.center i + box.halfWidth i * offset i := by
  let x := c.slabFreePoint z
  let η := slabBoxNormal z
  let offset := slabBoxOffset z
  have hface := c.coordinate_eq_iff_face (slabBoxPoint z)
  have hnormal := c.admissibleNormal_iff_boxRow u v w bal x τ η
  constructor
  · rintro ⟨hdom, hfixed, hOff, hbins, hn, hoff, hfull, hnull⟩
    have he : c.coordinate x = slabBoxPoint z := hface.mpr hfixed
    refine ⟨he, fun j => (slabBoxCoordinateValid_iff j.val _).mp (hdom j.val),
      hnormal.mpr ⟨hn, ?_, ?_⟩, hbins, hOff, ?_⟩
    · intro hface j
      rw [he]
      exact hfull hface j
    · intro r hr j hj
      rw [he]
      exact hnull r hr j hj
    · intro i hi
      rw [c.map_eq_boxMap u v w bal x, he]
      exact hoff i hi
  · rintro ⟨he, hdom, hn, hbins, hOff, hoff⟩
    have hb := c.coordinate_mem_box hdom
    rw [he] at hb
    obtain ⟨hn, hfull, hnull⟩ := hnormal.mp hn
    refine ⟨fun i => (slabBoxCoordinateValid_iff i _).mpr (hb i), hface.mp he, hOff, hbins,
      hn, ?_, ?_, ?_⟩
    · intro i hi
      rw [← he, ← c.map_eq_boxMap u v w bal x]
      exact hoff i hi
    · intro hface j
      rw [← he]
      exact hfull hface j
    · intro r hr j hj
      rw [← he]
      exact hnull r hr j hj

end Sandwich
