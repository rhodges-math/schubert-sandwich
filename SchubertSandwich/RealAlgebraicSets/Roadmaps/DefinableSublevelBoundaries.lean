import SchubertSandwich.RealAlgebraicSets.Roadmaps.CompactComponentComparison
import SchubertSandwich.RealAlgebraicSets.Roadmaps.BoxTopology

/-! # Component boundaries at finitely many critical points -/

namespace RealAlgebraicSets

open Set PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

omit [IsStrictOrderedRing K] in
/-- Distinct components cannot intersect. -/
theorem IsDefinableComponent.eq_of_inter {A B C : Set (Fin n → K)}
    (hB : IsDefinableComponent A B) (hC : IsDefinableComponent A C) (hi : (B ∩ C).Nonempty) :
    B = C :=
  subset_antisymm (hC.2.2 _ hB.1 hB.2.1 (inter_comm B C ▸ hi))
    (hB.2.2 _ hC.1 hC.2.1 hi)

private theorem boxOpenWithin_of_order_open [TopologicalSpace K] [OrderTopology K]
    (A : Set (Fin n → K)) {U : Set (Fin n → K)} (hU : IsOpen U) :
    BoxOpenWithin A U := by
  intro x hx
  obtain ⟨r, hr, h⟩ := exists_box_subset_of_isOpen hU hx.2
  exact ⟨r, hr, fun y _ hy => h y hy⟩

end RealAlgebraicSets
