import SchubertSandwich.RealAlgebraicSets.Roadmaps.CompactDefinableConnected

/-! # Definable and ordinary components of compact real sets -/

namespace RealAlgebraicSets

open Set PolynomialSystems

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

omit [IsStrictOrderedRing K] in
/-- Inserting any subset of the closure cannot disconnect a definably
connected set. -/
theorem IsDefinablyConnected.of_between_closure {A B : Set (Fin n → K)}
    (hA : IsDefinablyConnected A) (hAB : A ⊆ B) (hBA : B ⊆ boxClosure A) :
    IsDefinablyConnected B := by
  refine ⟨hA.1.mono hAB, ?_⟩
  intro U V hU hV hcover hd hneU hneV
  have hdisj : Disjoint (A ∩ U.points) (A ∩ V.points) :=
    hd.mono (inter_subset_inter_left _ hAB) (inter_subset_inter_left _ hAB)
  have hnear (S : PolynomiallyDefinableSet K n) (hS : BoxOpenWithin B S.points)
      (hne : (B ∩ S.points).Nonempty) : (A ∩ S.points).Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨r, hr, hp⟩ := hS x hx
    obtain ⟨y, hy, hyx⟩ := hBA hx.1 r hr
    exact ⟨y, hy, hp y (hAB hy) hyx⟩
  exact hA.2 U V (hU.restrict hAB) (hV.restrict hAB) (hAB.trans hcover) hdisj
    (hnear U hU hneU) (hnear V hV hneV)

/-- A definable component is relatively closed. -/
theorem IsDefinableComponent.relatively_closed {A C : Set (Fin n → K)}
    (hC : IsDefinableComponent A C) :
    A ∩ boxClosure C ⊆ C := by
  refine hC.2.2 _ inter_subset_left ?_ ?_
  · apply hC.2.1.of_between_closure ?_ inter_subset_right
    intro x hx
    exact ⟨hC.1 hx, fun r hr => ⟨x, hx, fun _ => by simpa only [sub_self, abs_zero] using hr⟩⟩
  · obtain ⟨x, hx⟩ := hC.2.1.1
    exact ⟨x, hx, hC.1 hx, fun r hr => ⟨x, hx, fun _ => by simpa only [sub_self, abs_zero]
      using hr⟩⟩

private theorem closure_eq_boxClosure (A : Set (Fin n → ℝ)) : closure A = boxClosure A := by
  ext x
  rw [Metric.mem_closure_iff]
  change (∀ r > (0 : ℝ), ∃ y ∈ A, dist x y < r) ↔ _
  change _ ↔ ∀ r > (0 : ℝ), ∃ y ∈ A, ∀ i, |y i - x i| < r
  refine forall_congr' fun r => imp_congr_right fun hr => ?_
  refine exists_congr fun y => and_congr Iff.rfl ?_
  rw [dist_comm, dist_pi_lt_iff hr]
  simp only [Real.dist_eq]

/-- In a compact real set, a definable component containing a point is
its ordinary connected component. -/
theorem definableComponent_eq_connected {A C : Set (Fin n → ℝ)}
    (hA : IsCompact A) (hC : IsDefinableComponent A C) {x : Fin n → ℝ} (hx : x ∈ C) :
    C = connectedComponentIn A x := by
  have hclosed : IsClosed C := by
    refine isClosed_of_closure_subset fun y hy => hC.relatively_closed ⟨?_, ?_⟩
    · exact closure_minimal hC.1 hA.isClosed hy
    · exact closure_eq_boxClosure C ▸ hy
  have hCC := hA.of_isClosed_subset hclosed hC.1
  apply subset_antisymm
  · exact (connected_of_compact_definablyConnected hCC hC.2.1).2.subset_connectedComponentIn hx hC.1
  · apply hC.2.2 _ (connectedComponentIn_subset _ _)
    · exact isDefinablyConnected_of_isConnected (isConnected_connectedComponentIn_iff.mpr (hC.1 hx))
    · exact ⟨x, hx, mem_connectedComponentIn (hC.1 hx)⟩

end RealAlgebraicSets
