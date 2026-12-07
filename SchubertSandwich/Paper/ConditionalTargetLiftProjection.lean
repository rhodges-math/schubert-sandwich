import SchubertSandwich.Paper.ConditionalTargetAlgebraicLift

/-! # Chart instances and the union of the signed projections -/

noncomputable section

namespace Sandwich

open Set RealAlgebraicSets Schubert.FinPermutation
open scoped Classical

/-- The retained objective is the chart pivot value plus its permitted offset. -/
def targetSlabOutput {ι : Type*} {d : ℕ} (box : TargetSlab d)
    (f : (ι → ℝ) → Fin d → ℝ) (τ : ℝ) (s : TargetSlabOriginal ι d → ℝ) : ℝ :=
  f (fun j => s (.inl j)) box.pivot + τ * s (.inr (.inr box.pivot))

/-- The coordinate box of each product chart or face has the expected interval endpoints. -/
theorem TargetChart.domain_eq_Icc {n : ℕ} (c : TargetChart n) :
    c.domain = Icc (fun i : c.Free => if i.val.val < n * (n - 1) then (0 : ℝ) else -1) 1 := by
  ext x
  constructor
  · intro h
    exact ⟨fun i => (h i).1, fun i => (h i).2⟩
  · intro h i
    exact ⟨h.1 i, h.2 i⟩

end Sandwich
