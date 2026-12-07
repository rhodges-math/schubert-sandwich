import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableBasicSublevel

/-! # Restricting definable sets by a polynomial height -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems PolynomiallyDefinableSet

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- Intersect a definable set with a polynomial height interval. -/
theorem exists_definable_closed_height_band
    (A : PolynomiallyDefinableSet K n) (G : MvPolynomial (Fin n) K) (a b : K) :
    ∃ T : PolynomiallyDefinableSet K n,
      T.points = A.points ∩ (fun x => eval x G) ⁻¹' Icc a b := by
  let P : Fin 0 → MvPolynomial (Fin n) K := Fin.elim0
  let Q : Fin 2 → MvPolynomial (Fin n) K := ![G - C a, C b - G]
  obtain ⟨B, hB⟩ := exists_definable_basicPolynomialPoints P Q
  refine ⟨A.inter B, ?_⟩
  ext x
  rw [PolynomiallyDefinableSet.mem_inter_iff, hB]
  change (x ∈ A.points ∧ x ∈ basicPolynomialPoints P Q) ↔ x ∈ A.points ∧ eval x G ∈ Icc a b
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨sub_nonneg.mp (by simpa [Q] using h.2 0), sub_nonneg.mp (by simpa [Q] using h.2 1)⟩
  · intro h
    refine ⟨fun i => Fin.elim0 i, ?_⟩
    refine Fin.cases ?_ (fun j => ?_)
    · simpa [Q] using h.1
    · exact Fin.cases (by simpa [Q] using h.2) (fun i => Fin.elim0 i) j

end RealAlgebraicSets
