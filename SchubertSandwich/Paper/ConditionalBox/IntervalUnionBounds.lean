import SchubertSandwich.Paper.ConditionalBox.LiftIntervalImages
import SchubertSandwich.Paper.ConditionalBox.LengthGrowth

/-! # Bounds on the components of the projected union -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets Set

/-- The summed length bound for one component of a finite interval union. -/
theorem intervalUnion_component_bound {m M : ℕ} {a b : Fin m → ℝ}
    {J : Set ℝ} (hJ : J = ⋃ i, Icc (a i) (b i)) (hm : m ≤ M)
    (hab : ∀ i, a i ≤ b i) {B : ℝ} (hB : 0 ≤ B) (hWidth : ∀ i, b i - a i ≤ B)
    {y : ℝ} (hy : y ∈ J) :
    ∃ l r : ℝ, l ≤ r ∧ connectedComponentIn J y = Icc l r ∧ r - l ≤ (M : ℝ) * B := by
  have h := projectedIntervals_union_width (I := Unit) (fun _ => m)
    (fun _ => a) (fun _ => b) hB (fun _ => hm) (fun _ => hab) (fun _ => hWidth) (x := y)
  have hCover : (⋃ _ : Unit, ⋃ i, Icc (a i) (b i)) = J := by rw [hJ, Set.iUnion_const]
  simpa only [hCover, Fintype.card_unit, one_mul] using h (hCover.symm ▸ hy)

end Sandwich
