import Mathlib.MeasureTheory.Constructions.Pi

/-! # Reindexing a finite product preserves volume -/

namespace MeasureTheory

/-- Reindexing a finite family by an equivalence preserves the volume of every image set. -/
theorem volume_image_precomp_equiv {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [MeasureSpace α] [SigmaFinite (volume : Measure α)] (e : ι ≃ κ) (s : Set (κ → α)) :
    volume ((fun x : κ → α => x ∘ e) '' s) = volume s := by
  let f := MeasurableEquiv.piCongrLeft (fun _ : κ => α) e
  have hf := volume_measurePreserving_piCongrLeft (fun _ : κ => α) e
  have heq : (fun x : κ → α => x ∘ e) '' s = f ⁻¹' s := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change f (y ∘ e) ∈ s
      have hfy : f (y ∘ e) = y := by
        funext j
        obtain ⟨i, rfl⟩ := e.surjective j
        exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ => α) e (y ∘ e) i
      rw [hfy]
      exact hy
    · intro hx
      refine ⟨f x, hx, ?_⟩
      funext i
      exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : κ => α) e x i
  rw [heq]
  exact hf.measure_preimage_equiv s

end MeasureTheory
