import SchubertSandwich.RealAlgebraicSets.Components

/-! # Limit points of nested compact components stay in the selected component -/

namespace PolynomialSystems

open RealAlgebraicSets Set Filter Topology

variable {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X]

/-- Two points common to all nested compact preconnected stages belong to the same
component of any set containing the intersection. -/
theorem mem_component_of_nested_stages (K : ℕ → Set X) (hmono : Antitone K)
    (hcompact : ∀ n, IsCompact (K n)) (hpre : ∀ n, IsPreconnected (K n))
    {Z : Set X} (hZ : (⋂ n, K n) ⊆ Z) {x y : X}
    (hx : ∀ n, x ∈ K n) (hy : ∀ n, y ∈ K n) : y ∈ connectedComponentIn Z x := by
  by_contra hxy
  have hyx : x ∉ connectedComponentIn Z y := by
    intro h
    have hZy : y ∈ Z := hZ (mem_iInter.mpr hy)
    apply hxy
    rw [← connectedComponentIn_eq h]
    exact mem_connectedComponentIn hZy
  let point : Bool → X := fun b => if b then y else x
  have hlim : (⋂ n, closure (⋃ k ≥ n, K k)) ⊆ Z := by
    intro u hu
    apply hZ
    apply mem_iInter.mpr
    intro n
    have hsub : (⋃ k ≥ n, K k) ⊆ K n := by
      intro v hv
      obtain ⟨k, hv⟩ := mem_iUnion.mp hv
      obtain ⟨hk, hv⟩ := mem_iUnion.mp hv
      exact hmono hk hv
    exact closure_minimal hsub (hcompact n).isClosed (mem_iInter.mp hu n)
  have hbound (n : ℕ) : ENat.card (ConnectedComponents (K n)) ≤ 1 := by
    let : PreconnectedSpace (K n) := isPreconnected_iff_preconnectedSpace.mp (hpre n)
    simp
  have hsep (i j : Bool) (h : i ≠ j) : point j ∉ connectedComponentIn Z (point i) := by
    cases i <;> cases j <;> simp_all [point]
  have hpts (n : ℕ) (i : Bool) : point i ∈ K n := by
    cases i <;> simp [point, hx, hy]
  have h := sample_card_le_of_compact_approximations (B := K 0) (hcompact 0)
    (fun n => hmono (Nat.zero_le n)) hlim point hsep hpts hbound
  simp at h

end PolynomialSystems
