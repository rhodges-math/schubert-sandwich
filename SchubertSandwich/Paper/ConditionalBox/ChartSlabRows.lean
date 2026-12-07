import SchubertSandwich.Paper.ConditionalBox.BoxDerivativeRows
import SchubertSandwich.Paper.ConditionalBox.SlabConstraintPolynomials

/-! # Extending free chart coordinates to a whole sign box -/

noncomputable section

namespace Sandwich

open Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- The coordinates declared radial in the box constraint system. -/
def TargetChart.slabRadial {n : ℕ} (i : Fin d[n]) : Bool :=
  decide (i.val < n * (n - 1))

/-- The fixed face viewed as a coordinate of the full box. -/
def TargetChart.slabFace {n : ℕ} (c : TargetChart n) : BoxSlabFace d[n] :=
  c.face.map fun f => (f.1.val, f.2)

private theorem slabFace_none_iff {n : ℕ} (c : TargetChart n) :
    c.slabFace = none ↔ c.face = none := by
  cases h : c.face <;> simp [TargetChart.slabFace, h]

private theorem slabFace_mem_iff {n : ℕ} (c : TargetChart n) (r : Fin d[n] × Bool) :
    r ∈ c.slabFace ↔ ∃ f ∈ c.face, (f.1.val, f.2) = r := by
  cases h : c.face <;> simp [TargetChart.slabFace, h, eq_comm]

/-- The coordinate extension preserves every free coordinate. -/
theorem TargetChart.coordinate_free {n : ℕ} (c : TargetChart n)
    (x : c.Free → ℝ) (j : c.Free) : c.coordinate x j.val = x j := by
  rw [TargetChart.coordinate, dite_eq_left j.property]

/-- Reinserting the fixed coordinate recovers exactly the full box points
satisfying the face equation. -/
theorem TargetChart.coordinate_eq_iff_face {n : ℕ} (c : TargetChart n) (x : Fin d[n] → ℝ) :
    c.coordinate (fun j : c.Free => x j.val) = x ↔
      ∀ r ∈ c.slabFace, x r.1 = if r.2 then 1 else 0 := by
  constructor
  · intro hx r hr
    obtain ⟨f, hf, rfl⟩ := (slabFace_mem_iff c r).mp hr
    rw [← hx]
    exact c.coordinate_on_face _ (by simpa only [Option.mem_def] using hf)
  · intro hx
    funext i
    by_cases hi : ∀ f ∈ c.face, i ≠ f.1.val
    · rw [TargetChart.coordinate, dite_eq_left hi]
    · push Not at hi
      obtain ⟨f, hf, he⟩ := hi
      have hc : c.face = some f := hf
      have hmem : (f.1.val, f.2) ∈ c.slabFace := by simp [TargetChart.slabFace, hc]
      rw [he, c.coordinate_on_face _ hc, hx _ hmem]

private theorem chartNormalEntry_eq_box {n : ℕ} (c : TargetChart n) [DecidableEq c.Free]
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (x : c.Free → ℝ) (η : Fin d[n] → ℝ) (j : c.Free) :
    chartNormalEntry (c.map u v w bal) x η j =
      chartNormalEntry (targetBoxMap c.negative u v w bal) (c.coordinate x) η j.val := by
  unfold chartNormalEntry
  rw [c.map_derivative_eq_boxMap u v w bal x j]

/-- The admissible normal is equivalent to the full box row constraint or
the left kernel on the free coordinates of the specified face. -/
theorem TargetChart.admissibleNormal_iff_boxRow {n : ℕ} (c : TargetChart n) [DecidableEq c.Free]
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (x : c.Free → ℝ) (τ : ℝ) (η : Fin d[n] → ℝ) :
    c.AdmissibleNormal (c.map u v w bal) x τ η ↔
      let entry := chartNormalEntry (targetBoxMap c.negative u v w bal) (c.coordinate x) η
      ‖η‖ = 1 ∧
        (c.slabFace = none → ∀ j, |entry j| ≤ Real.sqrt (↑(d[n] : ℕ) : ℝ) * τ) ∧
        ∀ r ∈ c.slabFace, ∀ j ≠ r.1, entry j = 0 := by
  classical
  let entry := chartNormalEntry (targetBoxMap c.negative u v w bal) (c.coordinate x) η
  have hrow (j : c.Free) : chartNormalEntry (c.map u v w bal) x η j = entry j.val :=
    chartNormalEntry_eq_box c u v w bal x η j
  constructor
  · intro h
    refine ⟨h.1, ?_, ?_⟩
    · intro hn j
      have hc := (slabFace_none_iff c).mp hn
      let k : c.Free := ⟨j, by simp [hc]⟩
      have hp := h.2
      rw [hc] at hp
      change |entry k.val| ≤ _
      rw [← hrow k]
      exact hp k
    · intro r hr j hj
      obtain ⟨f, hf, rfl⟩ := (slabFace_mem_iff c r).mp hr
      have hc : c.face = some f := by simpa only [Option.mem_def] using hf
      let k : c.Free := ⟨j, by
        intro g hg
        have he : f = g := by simpa only [hc, Option.mem_some_iff] using hg
        rwa [← he]⟩
      have hp := h.2
      rw [hc] at hp
      change entry k.val = 0
      rw [← hrow k]
      exact hp k
  · rintro ⟨hn, hbox, hface⟩
    rcases c with ⟨negative, face⟩
    cases face with
    | none =>
      refine ⟨hn, fun j => ?_⟩
      rw [hrow]
      exact hbox rfl j.val
    | some f =>
      refine ⟨hn, fun j => ?_⟩
      rw [hrow]
      exact hface (f.1.val, f.2) (by simp [TargetChart.slabFace]) j.val (j.property f (by simp))

end Sandwich
