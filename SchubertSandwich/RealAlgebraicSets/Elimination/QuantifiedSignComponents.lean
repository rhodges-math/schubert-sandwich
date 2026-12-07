import SchubertSandwich.RealAlgebraicSets.Elimination.ConnectedSignProjection

/-! # Quantifying over one block preserves constancy on projected sign components -/

namespace PolynomialSystems

open MvPolynomial Set

variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] [PreconnectedSpace T]
variable {m n d b : ℕ}

/-- The sign regions of the specialized polynomials in the total family. -/
def samplingSignRegion (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (base : T → Fin b → ℝ) (signs : Fin m → SignType) : Set (T × (Fin n → ℝ)) :=
  {p | ∀ i, SignType.sign (aeval p.2 (samplingSpecialize g (base p.1) i)) = signs i}

/-- A truth value constant on the connected sign components of the total
family remains constant after an existential block. -/
theorem exists_truth_iff_of_projectionProfile
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (hd : 1 < d) (he : Even d) (hG : ∀ i, (g i).totalDegree ≤ d - 1)
    (base : T → Fin b → ℝ) (hBase : Continuous base)
    (hProfile : ∀ (s : SamplingShape m n d) (a : SamplingProjectionAddress m n d) (u v : T),
      samplingBaseEval (base u) (samplingProjectionTest g s a) = 0 ↔
        samplingBaseEval (base v) (samplingProjectionTest g s a) = 0)
    (truth : T × (Fin n → ℝ) → Prop)
    (hTruth : ∀ signs p, p ∈ samplingSignRegion g base signs →
      ∀ q ∈ connectedComponentIn (samplingSignRegion g base signs) p, truth p ↔ truth q)
    (u v : T) : (∃ x, truth (u, x)) ↔ ∃ y, truth (v, y) := by
  have hDir (u v : T) (x : Fin n → ℝ) (ht : truth (u, x)) : ∃ y, truth (v, y) := by
    let signs := fun i => SignType.sign (aeval x (samplingSpecialize g (base u) i))
    have hmem : (u, x) ∈ samplingSignRegion g base signs := fun i => rfl
    have hProj : Prod.fst '' connectedComponentIn (samplingSignRegion g base signs) (u, x) = univ :=
      connected_signComponent_projection_eq g hd he hG base hBase hProfile signs u x hmem
    have hv : v ∈ Prod.fst '' connectedComponentIn (samplingSignRegion g base signs) (u, x) := by
      rw [hProj]
      exact mem_univ _
    obtain ⟨⟨w, y⟩, hy, hw⟩ := hv
    change w = v at hw
    subst w
    exact ⟨y, (hTruth signs (u, x) hmem (v, y) hy).mp ht⟩
  exact ⟨fun ⟨x, hx⟩ => hDir u v x hx, fun ⟨y, hy⟩ => hDir v u y hy⟩

/-- Universal blocks use the same projection tests by taking the complement
of the truth value on each component. -/
theorem forall_truth_iff_of_projectionProfile
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (hd : 1 < d) (he : Even d) (hG : ∀ i, (g i).totalDegree ≤ d - 1)
    (base : T → Fin b → ℝ) (hBase : Continuous base)
    (hProfile : ∀ (s : SamplingShape m n d) (a : SamplingProjectionAddress m n d) (u v : T),
      samplingBaseEval (base u) (samplingProjectionTest g s a) = 0 ↔
        samplingBaseEval (base v) (samplingProjectionTest g s a) = 0)
    (truth : T × (Fin n → ℝ) → Prop)
    (hTruth : ∀ signs p, p ∈ samplingSignRegion g base signs →
      ∀ q ∈ connectedComponentIn (samplingSignRegion g base signs) p, truth p ↔ truth q)
    (u v : T) : (∀ x, truth (u, x)) ↔ ∀ y, truth (v, y) := by
  classical
  have h := exists_truth_iff_of_projectionProfile g hd he hG base hBase hProfile (fun p => ¬truth p)
    (fun s p hp q hq => not_congr (hTruth s p hp q hq)) u v
  simpa only [not_exists, not_not] using not_congr h

end PolynomialSystems
