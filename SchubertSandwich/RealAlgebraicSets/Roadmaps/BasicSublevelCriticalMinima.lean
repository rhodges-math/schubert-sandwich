import SchubertSandwich.RealAlgebraicSets.Roadmaps.BasicRegularBoundary
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableBasicSublevel
import SchubertSandwich.RealAlgebraicSets.Roadmaps.StrictSublevelMinimizers

/-! # Critical minima in closed and strict polynomial sublevel components -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems PolynomiallyDefinableSet

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n E I : ℕ}

/-- A local minimum within a basic closed set cannot be regular for
the height and active rows. -/
theorem not_basicRegularPoint_of_local_minimum (hK : HasQuadraticFactors K)
    (f : ℝ →+* K) (hf : StrictMono f)
    (P : Fin E → MvPolynomial (Fin n) K) (Q : Fin I → MvPolynomial (Fin n) K)
    (G : MvPolynomial (Fin n) K) (x : Fin n → K)
    (hx : IsBoxLocalMinimum (basicPolynomialPoints P Q) (fun y => eval y G) x) :
    ¬BasicRegularPoint P Q G x := by
  intro hreg
  obtain ⟨hx, r, hr, hmin⟩ := hx
  have h := (basicRegularBoundary_approach_near hK f hf P Q G x hx hreg).1
  obtain ⟨y, hy, hnear⟩ := h r hr
  exact (not_le_of_gt hy.2) (hmin y hy.1 hnear)

/-- Each component of a closed sublevel of a bounded basic set
contains a bad-rank point attaining its least height. -/
theorem exists_closedSublevel_critical_min (hK : HasQuadraticFactors K)
    (f : ℝ →+* K) (hf : StrictMono f)
    (P : Fin E → MvPolynomial (Fin n) K) (Q : Fin I → MvPolynomial (Fin n) K)
    (G : MvPolynomial (Fin n) K) (a : K) (B : PolynomiallyDefinableSet K n)
    (hb : ∃ r > 0, ∀ x ∈ basicPolynomialPoints P Q, ∀ i, |x i| < r)
    (hB : IsDefinableComponent (basicPolynomialPoints P Q ∩ (fun y => eval y G) ⁻¹' Iic a)
      B.points) :
    ∃ x ∈ B.points, (∀ y ∈ B.points, eval x G ≤ eval y G) ∧ ¬BasicRegularPoint P Q G x := by
  obtain ⟨A, hA⟩ := exists_definable_basicPolynomialPoints P Q
  obtain ⟨T, hT⟩ := exists_definable_basic_closedSublevel P Q G a
  have hAT : T.points = A.points ∩ (fun x => eval x G) ⁻¹' Iic a := hA.symm ▸ hT
  have hclosed : boxClosure A.points ⊆ A.points := hA.symm ▸ boxClosed_basicPolynomialPoints P Q
  have hBT : IsDefinableComponent T.points B.points := hT.symm ▸ hB
  obtain ⟨x, hx, hmin, hloc⟩ := exists_sublevel_component_local_min hK f hf G A T B a
    hclosed (hA.symm ▸ hb) hAT hBT
  exact ⟨x, hx, hmin, not_basicRegularPoint_of_local_minimum hK f hf P Q G x (hA ▸ hloc)⟩

end RealAlgebraicSets
