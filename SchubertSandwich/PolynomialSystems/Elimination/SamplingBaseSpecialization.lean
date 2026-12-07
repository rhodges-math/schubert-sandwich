import SchubertSandwich.PolynomialSystems.Elimination.SamplingProjectionProfile
import Mathlib.Topology.Algebra.MvPolynomial

/-! # Continuous specialization of the base variables in a sampling family -/

namespace PolynomialSystems

open MvPolynomial

variable {m n d b : ℕ}

/-- Evaluate the integer polynomial in the base coordinates. -/
def samplingBaseEval (x : Fin b → ℝ) : MvPolynomial (Fin b) ℤ →+* ℝ :=
  eval₂Hom (Int.castRingHom ℝ) x

/-- Regard the input polynomials as polynomials in the fiber coordinates. -/
noncomputable def samplingSpecialize (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (x : Fin b → ℝ) (i : Fin m) : MvPolynomial (Fin n) ℝ :=
  map (samplingBaseEval x) (g i)

/-- Evaluating the coefficient ring at the base coordinates is continuous. -/
theorem continuous_samplingBaseEval (p : MvPolynomial (Fin b) ℤ) :
    Continuous (fun x : Fin b → ℝ => samplingBaseEval x p) := by
  have h := (map (Int.castRingHom ℝ) p).continuous_eval
  convert h using 1
  funext x
  rw [eval_map]
  rfl

variable {T : Type*} [TopologicalSpace T]

/-- Each parameter coefficient varies continuously with the base coordinates. -/
theorem continuous_sampleParameterCoeff (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (x : T → Fin b → ℝ) (hx : Continuous x) (s : SamplingShape m n d) (j : ℕ) :
    Continuous (fun t => (sampleParameterPolynomial (samplingSpecialize g (x t)) s).coeff j) := by
  have he (t : T) : (sampleParameterPolynomial (samplingSpecialize g (x t)) s).coeff j =
      samplingBaseEval (x t) ((sampleParameterPolynomial g s).coeff j) := by
    unfold samplingSpecialize
    rw [← map_sampleParameterPolynomial (samplingBaseEval (x t)) g s, Polynomial.coeff_map]
  simp_rw [he]
  exact (continuous_samplingBaseEval _).comp hx

/-- Each chart coefficient varies continuously with the base coordinates. -/
theorem continuous_sampleChartCoeff (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (x : T → Fin b → ℝ) (hx : Continuous x) (s : SamplingShape m n d) (i : Option (Fin n)) (j : ℕ) :
    Continuous (fun t => (sampleChartCoordinates (samplingSpecialize g (x t)) s i).coeff j) := by
  have he (t : T) : (sampleChartCoordinates (samplingSpecialize g (x t)) s i).coeff j =
      samplingBaseEval (x t) ((sampleChartCoordinates g s i).coeff j) := by
    unfold samplingSpecialize
    rw [← map_sampleChartCoordinates (samplingBaseEval (x t)) g s, Polynomial.coeff_map]
  simp_rw [he]
  exact (continuous_samplingBaseEval _).comp hx

/-- Each auxiliary test coefficient varies continuously with the base coordinates. -/
theorem continuous_sampleTestCoeff (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin b) ℤ))
    (x : T → Fin b → ℝ) (hx : Continuous x) (s : SamplingShape m n d) (i : Fin m) (j : ℕ) :
    Continuous (fun t => (sampleChartTest (samplingSpecialize g (x t)) s i).coeff j) := by
  have he (t : T) : (sampleChartTest (samplingSpecialize g (x t)) s i).coeff j =
      samplingBaseEval (x t) ((sampleChartTest g s i).coeff j) := by
    unfold samplingSpecialize
    rw [← map_sampleChartTest (samplingBaseEval (x t)) g s, Polynomial.coeff_map]
  simp_rw [he]
  exact (continuous_samplingBaseEval _).comp hx

end PolynomialSystems
