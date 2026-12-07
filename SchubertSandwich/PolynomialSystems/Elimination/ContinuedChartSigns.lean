import SchubertSandwich.PolynomialSystems.Elimination.ChartNormalization
import SchubertSandwich.PolynomialSystems.Elimination.ProjectedChartTests

/-! # Homogeneous chart test signs along a real section -/

namespace PolynomialSystems

open MvPolynomial
variable {T : Type*} {m n d : ℕ}

/-- A fixed chart test profile and a nonzero denominator preserve the
original signs at every point of the section. -/
theorem signs_along_real_chart (G : T → Fin m → MvPolynomial (Fin n) ℝ)
    (U : T → Option (Fin n) → Polynomial ℝ)
    (hd : ∀ t i, (G t i).totalDegree ≤ d) (he : Even d)
    (ρ : T → ℝ) (hDen : ∀ t, (U t none).eval (ρ t) ≠ 0)
    (u : T) (r : ℝ) (hr : (U u none).eval r ≠ 0)
    (s : Fin m → SignType)
    (hAt : ∀ i, SignType.sign (aeval (realChartPoint (U u) r) (G u i)) = s i)
    (hTest : ∀ i t, SignType.sign ((chartSignPolynomial (G t i) d (U t)).eval (ρ t)) =
      SignType.sign ((chartSignPolynomial (G u i) d (U u)).eval r)) :
    ∀ t i, SignType.sign (aeval (realChartPoint (U t) (ρ t)) (G t i)) = s i := by
  intro t i
  calc
    _ = SignType.sign ((chartSignPolynomial (G t i) d (U t)).eval (ρ t)) :=
      (sign_eval_chartSignPolynomial_real _ (hd t i) he _ _ (hDen t)).symm
    _ = SignType.sign ((chartSignPolynomial (G u i) d (U u)).eval r) := hTest i t
    _ = SignType.sign (aeval (realChartPoint (U u) r) (G u i)) :=
      sign_eval_chartSignPolynomial_real _ (hd u i) he _ _ hr
    _ = _ := hAt i

end PolynomialSystems
