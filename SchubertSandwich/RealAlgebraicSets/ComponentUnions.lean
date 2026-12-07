import SchubertSandwich.RealAlgebraicSets.WeakInequalities
import Mathlib.Topology.Separation.Basic

/-! # Projected sets and finite unions

Every connected component of a union is reached by a connected
component of at least one of its pieces. For finite subsets of
Hausdorff spaces, every component consists of just one point.
-/

namespace RealAlgebraicSets

open Set

/-- The uniform bound sums over a finite family of sets. -/
theorem iUnion_componentCount_le {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (S : ι → Set X) (C : ℕ) (hC : ∀ i, ENat.card (ConnectedComponents (S i)) ≤ C) :
    ENat.card (ConnectedComponents (⋃ i, S i)) ≤ ((Fintype.card ι * C : ℕ) : ℕ∞) := by
  classical
  let e (i : ι) : S i → (⋃ j, S j : Set X) := fun x =>
    ⟨x.val, mem_iUnion.mpr ⟨i, x.property⟩⟩
  have he (i : ι) : Continuous (e i) :=
    (continuous_subtype_val : Continuous fun x : S i => x.val).subtype_mk _
  let m (z : Σ i, ConnectedComponents (S i)) := (he z.1).connectedComponentsMap z.2
  have hm : Function.Surjective m := by
    intro t
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe t
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    refine ⟨⟨i, ConnectedComponents.mk ⟨x.val, hi⟩⟩, ?_⟩
    exact (he i).connectedComponentsMap_mk ⟨x.val, hi⟩
  obtain ⟨g, hg⟩ := hm.hasRightInverse
  refine (ENat.card_le_card_of_injective hg.injective).trans ?_
  have hf (i : ι) : Finite (ConnectedComponents (S i)) :=
    ENat.card_lt_top.mp ((hC i).trans_lt (ENat.natCast_lt_top C))
  let F (i : ι) := Fintype.ofFinite (ConnectedComponents (S i))
  let (i : ι) : Fintype (ConnectedComponents (S i)) := F i
  have hN (i : ι) : Fintype.card (ConnectedComponents (S i)) ≤ C := by
    exact_mod_cast (by simpa only [ENat.card_eq_coe_fintype_card] using hC i :
      (Fintype.card (ConnectedComponents (S i)) : ℕ∞) ≤ C)
  rw [ENat.card_eq_coe_fintype_card, Fintype.card_sigma]
  exact_mod_cast (calc
    _ ≤ ∑ _i : ι, C := Finset.sum_le_sum fun i _ => hN i
    _ = Fintype.card ι * C := by simp)

/-- Continuous images of bounded-degree polynomial constraints retain the degree-based bound. -/
theorem image_weakZeroSet_componentCount_le {X σ ι κ : Type*} [TopologicalSpace X]
    [Fintype σ] [Fintype ι] [Fintype κ] {p : ι → MvPolynomial σ ℝ}
    {q : κ → MvPolynomial σ ℝ} {D : ℕ} (hD : 2 ≤ D)
    (hp : ∀ i, (p i).totalDegree ≤ D) (hq : ∀ j, (q j).totalDegree ≤ D)
    {f : (σ → ℝ) → X} (hf : ContinuousOn f (weakZeroSet p q)) :
    ENat.card (ConnectedComponents (f '' weakZeroSet p q)) ≤
      (2 * max D 1) ^ (Fintype.card σ + Fintype.card κ) :=
  (image_componentCount_le _ hf).trans (weakZeroSet_componentCount_le hD hp hq)

end RealAlgebraicSets
