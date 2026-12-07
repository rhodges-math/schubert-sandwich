import SchubertSandwich.RealAlgebraicSets.Roadmaps.FiniteDefinableComponents
import SchubertSandwich.RealAlgebraicSets.Roadmaps.CompactComponentComparison

/-! # Replacing regular outer traces by their boundary slices -/

namespace RealAlgebraicSets

open Set PolynomialSystems

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n : ℕ}

/-- The central band of a connected set is connected if each outer
component has a connected slice on it and all outer overlaps lie in it.
The proof uses the finite closed cover by the central and outer
components. -/
theorem isDefinablyConnected_central_band {ι : Type*} [Fintype ι]
    (hK : HasQuadraticFactors K) (C : Set (Fin n → K)) (W : PolynomiallyDefinableSet K n)
    (O : ι → PolynomiallyDefinableSet K n) (hC : IsDefinablyConnected C)
    (hcover : C = W.points ∪ ⋃ i, (O i).points)
    (hWclosed : boxClosure W.points ⊆ W.points) (hOclosed : ∀ i, boxClosure (O i).points ⊆
      (O i).points)
    (htrace : ∀ i, IsDefinablyConnected ((O i).points ∩ W.points))
    (hsep : ∀ i j, i ≠ j → (O i).points ∩ (O j).points ⊆ W.points) :
    IsDefinablyConnected W.points := by
  classical
  obtain ⟨r, B, hB, _, hBc⟩ := exists_finite_definable_component_cover hK W
  let R : ι ⊕ Fin r → PolynomiallyDefinableSet K n := Sum.elim O B
  have hRclosed (j : ι ⊕ Fin r) : boxClosure (R j).points ⊆ (R j).points := by
    cases j with
    | inl i => exact hOclosed i
    | inr i =>
      intro x hx
      have h := hWclosed (fun s hs => by
        obtain ⟨y, hy, hyx⟩ := hx s hs
        exact ⟨y, (hB i).1 hy, hyx⟩)
      exact (hB i).relatively_closed ⟨h, hx⟩
  have hR : (⋃ j, (R j).points) = C := by
    ext x
    rw [hcover, ← hBc]
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      cases i with
      | inl i => exact Or.inr ⟨i, hi⟩
      | inr i => exact Or.inl ⟨i, hi⟩
    · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
      · exact ⟨Sum.inr i, hi⟩
      · exact ⟨Sum.inl i, hi⟩
  have hWsub : W.points ⊆ C := hcover.symm ▸ subset_union_left
  have h := isDefinablyConnected_of_closed_cover R hRclosed (hR.symm ▸ hC) W.points
    (fun j => by
      cases j with
      | inl i => exact htrace i
      | inr i =>
        change IsDefinablyConnected ((B i).points ∩ W.points)
        rw [inter_eq_left.mpr (hB i).1]
        exact (hB i).2.1)
    (fun j l hne x hx => by
      cases j with
      | inr i => exact (hB i).1 hx.1
      | inl i =>
        cases l with
        | inr j => exact (hB j).1 hx.2
        | inl j => exact hsep i j (fun he => hne (congrArg Sum.inl he)) hx)
  rwa [hR, inter_eq_right.mpr hWsub] at h

end RealAlgebraicSets
