import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.StationarityPolynomial
import SchubertSandwich.PolynomialSystems.Elimination.SamplingShape

/-! # The padded stationarity pencil for one sampling shape -/

namespace PolynomialSystems

open MvPolynomial
open scoped Classical

variable {K : Type*} [CommRing K] {m n d : ℕ}

/-- The deformation of a lifted constraint over the inner parameter. -/
noncomputable def samplingFeasibilityLine (g : Fin m → MvPolynomial (Fin n) K)
    (j : LiftedSignTest (Fin m)) : MvPolynomial (Fin (n + 1)) (Polynomial K) :=
  polynomialLine (finiteLiftedSignTest g j) (diagonalMomentConstraint d (samplingRowValue
    (some j) : K))

/-- The objective uses the fixed moment row without an inner perturbation. -/
noncomputable def samplingObjectiveLine (n d m : ℕ) : MvPolynomial (Fin (n + 1)) (Polynomial K) :=
  map Polynomial.C (diagonalMomentConstraint d (samplingRowValue (none : Option (LiftedSignTest
    (Fin m))) : K))

/-- Keep the fixed slot layout until the gradient determinant is evaluated. -/
noncomputable def samplingPaddedStationarity (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) : MvPolynomial (Fin (n + 1)) (Polynomial K) :=
  paddedStationarityPolynomial (samplingObjectiveLine n d m) (samplingFeasibilityLine (d :=
    d) g) s.rows

/-- The fixed slot construction has the exact active-set stationarity polynomial. -/
theorem samplingPaddedStationarity_eq (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape
    m n d) :
    samplingPaddedStationarity g s =
      deformedStationarityLine (diagonalMomentConstraint d (samplingRowValue (none :
        Option (LiftedSignTest (Fin m))) : K)) (finiteLiftedSignTest g)
        (fun i => (samplingRowValue (some i) : K)) d (addressedActiveSet s.rows) := by
  rw [samplingPaddedStationarity, paddedStationarityPolynomial_eq]
  rfl

/-- The projected coefficient used by the sampling construction is the one
computed from the padded stationarity pencil. -/
theorem sampleResultantCoefficient_padded (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape
    m n d) :
    sampleResultantCoefficient g s =
      projectedGradientCoefficient (samplingPaddedStationarity g s)
        (negativePurePowers (2 * d * (1 + (n + 1)))) (sampleEquationDegree n d)
        s.outerOrder s.innerOrder s.liftOrder := by
  rw [samplingPaddedStationarity_eq]
  rfl

end PolynomialSystems
