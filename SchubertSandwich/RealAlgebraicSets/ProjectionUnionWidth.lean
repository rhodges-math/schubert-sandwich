import SchubertSandwich.RealAlgebraicSets.IntervalComponents
import Mathlib.Data.Fintype.Sigma

/-! # Uniform widths for a finite union of families of intervals -/

namespace RealAlgebraicSets

open Set

/-- An enclosing family bound controls the length of each component after all
separate interval families have been put together. -/
theorem projectedIntervals_union_width {I : Type*} [Fintype I] (m : I → ℕ)
    (a b : ∀ i, Fin (m i) → ℝ) {M : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hm : ∀ i, m i ≤ M) (hab : ∀ i j, a i j ≤ b i j)
    (hw : ∀ i j, b i j - a i j ≤ B)
    {x : ℝ} (hx : x ∈ ⋃ i, ⋃ j, Icc (a i j) (b i j)) :
    ∃ l r : ℝ, l ≤ r ∧ connectedComponentIn (⋃ i, ⋃ j, Icc (a i j) (b i j)) x = Icc l r ∧
      r - l ≤ ((Fintype.card I * M : ℕ) : ℝ) * B := by
  classical
  let K := Σ i, Fin (m i)
  let A (k : K) := a k.1 k.2
  let B' (k : K) := b k.1 k.2
  have hU : (⋃ k : K, Icc (A k) (B' k)) = ⋃ i, ⋃ j, Icc (a i j) (b i j) := by
    ext y
    simp only [mem_iUnion]
    exact ⟨fun ⟨⟨i, j⟩, h⟩ => ⟨i, j, h⟩, fun ⟨i, j, h⟩ => ⟨⟨i, j⟩, h⟩⟩
  obtain ⟨l, r, hlr, he, h⟩ := finiteUnion_interval_component A B' (fun k => hab k.1 k.2)
    (hU.symm ▸ hx)
  rw [hU] at he
  refine ⟨l, r, hlr, he, h.trans ?_⟩
  let S := {i : K // Icc (A i) (B' i) ⊆ connectedComponentIn (⋃ k, Icc (A k) (B' k)) x}
  have hK : Fintype.card K ≤ Fintype.card I * M := by
    simp only [K, Fintype.card_sigma, Fintype.card_fin]
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : I => M) (fun i _ => hm i)
  change (∑ k : S, (B' k.val - A k.val)) ≤ _
  calc
    _ ≤ ∑ _ : S, B := Finset.sum_le_sum fun i _ => hw i.val.1 i.val.2
    _ = Fintype.card S * B := by simp [nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hB
      exact_mod_cast (Fintype.card_le_of_injective (Subtype.val : S → K)
        Subtype.val_injective).trans hK

end RealAlgebraicSets
