import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableSetPolynomialMinima
import SchubertSandwich.RealAlgebraicSets.Roadmaps.FiniteDefinableComponents
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableComponentsOpen

/-! # Local minima obtained by minimizing within a sublevel component -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n : ℕ}

/-- A local minimum is taken relative to coordinate boxes in the given set. -/
def IsBoxLocalMinimum (A : Set (Fin n → K)) (G : (Fin n → K) → K) (x : Fin n → K) : Prop :=
  x ∈ A ∧ ∃ r > 0, ∀ y ∈ A, (∀ i, |y i - x i| < r) → G x ≤ G y

omit [IsRealClosed K] in
/-- A component of a box-closed set is box-closed. -/
theorem IsDefinableComponent.boxClosed_of_boxClosed {A B : Set (Fin n → K)}
    (hB : IsDefinableComponent A B) (hA : boxClosure A ⊆ A) :
    boxClosure B ⊆ B := by
  intro x hx
  apply hB.relatively_closed
  refine ⟨hA ?_, hx⟩
  intro r hr
  obtain ⟨y, hy, hyx⟩ := hx r hr
  exact ⟨y, hB.1 hy, hyx⟩

/-- Minimizing a polynomial within a chosen connected component of
a closed sublevel gives a local minimum on the entire original set. -/
theorem exists_sublevel_component_local_min (hK : HasQuadraticFactors K)
    (f : ℝ →+* K) (hf : StrictMono f) (G : MvPolynomial (Fin n) K)
    (A T C : PolynomiallyDefinableSet K n) (a : K)
    (hA : boxClosure A.points ⊆ A.points)
    (hbound : ∃ r > 0, ∀ x ∈ A.points, ∀ i, |x i| < r)
    (hT : T.points = A.points ∩ (fun x => eval x G) ⁻¹' Iic a)
    (hC : IsDefinableComponent T.points C.points) :
    ∃ x ∈ C.points, (∀ y ∈ C.points, eval x G ≤ eval y G) ∧
      IsBoxLocalMinimum A.points (fun y => eval y G) x := by
  let : TopologicalSpace K := Preorder.topology K
  let : OrderTopology K := ⟨rfl⟩
  have hclosedA : IsClosed A.points :=
    closure_subset_iff_isClosed.mp (boxClosure_eq_closure A.points ▸ hA)
  have hclosedT : IsClosed T.points := by
    rw [hT]
    exact hclosedA.inter (isClosed_Iic.preimage (continuous_eval G))
  have hTcl : boxClosure T.points ⊆ T.points := (boxClosure_eq_closure T.points).symm ▸
    hclosedT.closure_subset
  have hCT : C.points ⊆ A.points ∩ (fun x => eval x G) ⁻¹' Iic a := hT ▸ hC.1
  have hCA : C.points ⊆ A.points := hCT.trans inter_subset_left
  obtain ⟨R, hR, hRbound⟩ := hbound
  obtain ⟨x, hx, hxMin⟩ := exists_min_polynomial_on_definable_set hK f hf C G hC.2.1.1
    ⟨R, hR, fun y hy => hRbound y (hCA hy)⟩ (hC.boxClosed_of_boxClosed hTcl)
  obtain ⟨m, P, hP, _, hcover⟩ := exists_finite_definable_component_cover hK T
  have hcompOpen := hC.boxOpenWithin_of_finite_cover (fun i : Fin m => (P i).points) hcover.symm
    (fun i _ => (hP i).2.1)
  obtain ⟨r, hr, hnear⟩ := hcompOpen x ⟨hC.1 hx, hx⟩
  refine ⟨x, hx, hxMin, hCA hx, r, hr, fun y hy hyx => ?_⟩
  by_contra! hyG
  have hxG : eval x G ≤ a := (hCT hx).2
  have hyT : y ∈ T.points := hT.symm ▸ ⟨hy, hyG.le.trans hxG⟩
  exact (not_le_of_gt hyG) (hxMin y (hnear y hyT hyx))

end RealAlgebraicSets
