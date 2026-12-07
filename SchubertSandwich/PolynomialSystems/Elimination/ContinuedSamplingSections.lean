import SchubertSandwich.PolynomialSystems.Elimination.SamplingBaseSpecialization
import SchubertSandwich.PolynomialSystems.Elimination.ChartNormalization

/-! # Continuing a bounded chart across one projection stratum -/

namespace PolynomialSystems

open MvPolynomial Set
variable {T : Type*} [TopologicalSpace T] [FirstCountableTopology T] [PreconnectedSpace T]
variable {m n d b : ℕ}

/-- A nonzero denominator value requires a nonzero parameter polynomial. -/
theorem sampleParameter_ne_zero_of_denominator
    (g : Fin m → MvPolynomial (Fin n) ℝ) (s : SamplingShape m n d) (r : ℝ)
    (h : (sampleChartCoordinates g s none).eval r ≠ 0) : sampleParameterPolynomial g s ≠ 0 := by
  intro hP
  apply h
  change (Polynomial.C ((s.chartOrder.val + 1 : ℕ) : ℝ) *
    Polynomial.hasseDeriv (s.chartOrder.val + 1) (sampleParameterPolynomial g s)).eval r = 0
  rw [hP, map_zero, mul_zero, Polynomial.eval_zero]

/-- Evaluating at base coordinates preserves the zero profile of the projected tests. -/
theorem zero_projection_profile_specialize (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b)
  ℤ))
    (s : SamplingShape m n d) (a : SamplingProjectionAddress m n d) (x y : Fin b → ℝ)
    (h : samplingBaseEval x (samplingProjectionTest g s a) = 0 ↔
      samplingBaseEval y (samplingProjectionTest g s a) = 0) :
    samplingProjectionTest (samplingSpecialize g x) s a = 0 ↔
      samplingProjectionTest (samplingSpecialize g y) s a = 0 := by
  unfold samplingSpecialize
  rwa [map_samplingProjectionTest, map_samplingProjectionTest] at h

/-- Extend one root and its chart coordinates using the fixed degrees and
gcd degrees detected by the projected tests. -/
theorem exists_sampling_chart_section
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (base : T → Fin b → ℝ) (hBase : Continuous base) (s : SamplingShape m n d)
    (hZ : ∀ (u v : T) a,
      samplingProjectionTest (samplingSpecialize g (base u)) s a = 0 ↔
        samplingProjectionTest (samplingSpecialize g (base v)) s a = 0)
    (u : T) (r : ℝ)
    (hRoot : (sampleParameterPolynomial (samplingSpecialize g (base u)) s).IsRoot r)
    (hDenom : (sampleChartCoordinates (samplingSpecialize g (base u)) s none).eval r ≠ 0) :
    let G := fun v => samplingSpecialize g (base v)
    let U := fun v => sampleChartCoordinates (G v) s
    ∃ ρ : T → ℝ, ρ u = r ∧ (∀ v, (U v none).eval (ρ v) ≠ 0) ∧
      Continuous (fun v => realChartPoint (U v) (ρ v)) ∧
      ∀ i v, SignType.sign ((sampleChartTest (G v) s i).eval (ρ v)) =
        SignType.sign ((sampleChartTest (G u) s i).eval r) := by
  let G := fun v => samplingSpecialize g (base v)
  let P := fun v => sampleParameterPolynomial (G v) s
  let U := fun j v => sampleChartCoordinates (G v) s j
  let Q := fun i v => sampleChartTest (G v) s i
  have hDegree (v w : T) := (samplingProjection_profile_degrees (G v) (G w) s (hZ v w)).1
  have hP (v : T) : P v ≠ 0 := fun h =>
    sampleParameter_ne_zero_of_denominator (G u) s r hDenom ((hDegree v u).2.mp h)
  have hGcd (a : SamplingTestTarget m) (v w : T) :=
    samplingProjection_profile_gcd (G v) (G w) s (hP v) (hZ v w) a
  obtain ⟨ρ, _, hρ, _, hD, hCont, hTest⟩ := exists_sampling_chart_of_gcdDegrees P U Q hP
    (fun v => (hDegree v u).1) (fun j v => sampleChartCoordinates_degree_le (G v) s j)
    (fun i v => sampleChartTest_degree_le (G v) s i)
    (fun j _ => continuous_sampleParameterCoeff g base hBase s j)
    (continuous_sampleChartCoeff g base hBase s) (continuous_sampleTestCoeff g base hBase s)
    (hGcd none) (hGcd (some none)) (fun i => hGcd (some (some i))) u r hRoot hDenom
  exact ⟨ρ, hρ, hD, hCont, hTest⟩

end PolynomialSystems
