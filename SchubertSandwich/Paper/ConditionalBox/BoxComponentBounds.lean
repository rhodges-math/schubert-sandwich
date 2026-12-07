import SchubertSandwich.Paper.ConditionalBox.SlabIntervals

/-! # The uniform statement for projected chart components -/

namespace Sandwich

open Set Schubert.FinPermutation

/-- Uniform component length in a signed box or radial face, for compact normal
bins and off-pivot output intervals. -/
def TargetAdmissibleBoxComponents : Prop := by
  classical
  exact ∃ k : ℕ, 1 ≤ k ∧ ∀ {n : ℕ}, 2 ≤ n → ∀ (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) (c : TargetChart n)
    (box : TargetSlab (2 * (n * n))), box.Valid → ∀ {τ : ℝ}, 0 < τ →
    let J := box.admissibleProjection c (c.map u v w bal) τ
    Finite (ConnectedComponents J) ∧ ∀ y ∈ J, ∃ a b : ℝ, a ≤ b ∧
      connectedComponentIn J y = Icc a b ∧ b - a ≤ box.widthBound ((2 ^ (n ^ k) : ℕ) : ℝ) τ

end Sandwich
