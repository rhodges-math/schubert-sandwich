import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableRootCounts
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRootContinuation
import SchubertSandwich.PolynomialSystems.Roadmaps.RegularSpecialization

/-! # Continuity of a selected algebraic root near a parameter endpoint -/

namespace RealAlgebraicSets

open Set Polynomial PolynomialSystems

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

omit [IsStrictOrderedRing K] [IsRealClosed K] in
/-- The ordinal of a root in an exhaustive sorted enumeration. -/
theorem rootsBelow_sorted {m : ℕ} {p : Polynomial K} (hp : p ≠ 0)
    (r : Fin m → K) (hsort : StrictMono r) (hroot : ∀ i, p.IsRoot (r i))
    (hfull : ∀ x, p.IsRoot x → ∃ i, r i = x) (i : Fin m) :
    rootsBelow p (r i) = i.val := by
  apply (rootsBelow_eq_iff_exists_enumeration hp _ _).mpr
  let small : Fin i.val ↪ Fin m := Fin.castLEEmb i.isLt.le
  refine ⟨r ∘ small, hsort.injective.comp small.injective, fun j => ?_, fun x hx hlt => ?_⟩
  · exact ⟨hroot (small j), hsort (show small j < i from j.isLt)⟩
  · obtain ⟨j, rfl⟩ := hfull x hx
    have hj : j < i := hsort.lt_iff_lt.mp hlt
    exact ⟨⟨j.val, hj⟩, rfl⟩

variable [TopologicalSpace K] [OrderTopology K]

private theorem continuousOn_regular_sorted_bivariate (hK : HasQuadraticFactors K)
    (q : Polynomial (Polynomial K)) {S : Set K} {m : ℕ} (r : K → Fin m → K)
    (hspec : ∀ t ∈ S, StrictMono (r t) ∧
      (∀ i, (q.map (evalRingHom t)).IsRoot (r t i)) ∧
      ∀ x, (q.map (evalRingHom t)).IsRoot x → ∃ i, r t i = x)
    (hsep : ∀ t ∈ S, (q.map (evalRingHom t)).Separable) (i : Fin m) :
    ContinuousOn (fun t => r t i) S := by
  have hcont (y : K) : ContinuousOn (fun t => (q.map (evalRingHom t)).eval y) S := by
    simp_rw [map_evalRingHom_eval]
    exact (q.eval (C y)).continuous.continuousOn
  apply continuousOn_sorted_roots hK (fun t => q.map (evalRingHom t)) r hcont
    (fun t ht => (hspec t ht).1) (fun t ht => (hspec t ht).2.1)
    (fun t ht => (hspec t ht).2.2)
  intro t ht j
  simpa only [Polynomial.eval₂_id] using (hsep t ht).eval₂_derivative_ne_zero (RingHom.id K)
    ((hspec t ht).2.1 j)

end RealAlgebraicSets
