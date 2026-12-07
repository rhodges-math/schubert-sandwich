import SchubertSandwich.PolynomialSystems.Elimination.ContinuedChartSigns
import SchubertSandwich.PolynomialSystems.Elimination.ContinuationCoversComponents

/-! # Projection by a family of continued real charts -/

namespace PolynomialSystems

open Set MvPolynomial

variable {T A : Type*} [TopologicalSpace T] [PreconnectedSpace T]
variable {m n d : ℕ}

/-- The chart section argument only uses the root, the denominator and the
signs of the homogenized tests at each continued value. -/
theorem signComponent_projection_of_charts
    (G : T → Fin m → MvPolynomial (Fin n) ℝ) (hD : ∀ t i, (G t i).totalDegree ≤ d) (he : Even d)
    (P : A → T → Polynomial ℝ) (U : A → T → Option (Fin n) → Polynomial ℝ)
    (signs : Fin m → SignType)
    (hCover : ∀ t x, (∀ i, SignType.sign (aeval x (G t i)) = signs i) →
      ∃ a r, (P a t).IsRoot r ∧ (U a t none).eval r ≠ 0 ∧
        realChartPoint (U a t) r ∈ connectedComponentIn
          {y | ∀ i, SignType.sign (aeval y (G t i)) = signs i} x)
    (hContinue : ∀ a t r, (P a t).IsRoot r → (U a t none).eval r ≠ 0 →
      ∃ ρ : T → ℝ, ρ t = r ∧ (∀ u, (U a u none).eval (ρ u) ≠ 0) ∧
        Continuous (fun u => realChartPoint (U a u) (ρ u)) ∧
        ∀ i u, SignType.sign ((chartSignPolynomial (G u i) d (U a u)).eval (ρ u)) =
          SignType.sign ((chartSignPolynomial (G t i) d (U a t)).eval r))
    (t : T) (x : Fin n → ℝ) (hx : ∀ i, SignType.sign (aeval x (G t i)) = signs i) :
    let S : Set (T × (Fin n → ℝ)) := {p | ∀ i, SignType.sign (aeval p.2 (G p.1 i)) = signs i}
    Prod.fst '' connectedComponentIn S (t, x) = univ := by
  let S : Set (T × (Fin n → ℝ)) := {p | ∀ i, SignType.sign (aeval p.2 (G p.1 i)) = signs i}
  refine component_proj_univ_of_sections S ?_ t x hx
  intro u y hy
  obtain ⟨a, r, hR, hDen, hAt⟩ := hCover u y hy
  obtain ⟨ρ, hρ, hNonzero, hCont, hTest⟩ := hContinue a u r hR hDen
  let f : T → Fin n → ℝ := fun v => realChartPoint (U a v) (ρ v)
  have hPoint : ∀ i, SignType.sign (aeval (realChartPoint (U a u) r) (G u i)) = signs i :=
    connectedComponentIn_subset _ _ hAt
  refine ⟨f, hCont, signs_along_real_chart G (U a) hD he ρ hNonzero u r hDen signs hPoint hTest, ?_⟩
  change realChartPoint (U a u) (ρ u) ∈ _
  rw [hρ]
  exact hAt

end PolynomialSystems
