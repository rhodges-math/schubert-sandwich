import SchubertSandwich.PolynomialSystems.Elimination.SamplingRowAddresses
import SchubertSandwich.PolynomialSystems.Elimination.ProjectedResultantAddressBounds
import SchubertSandwich.PolynomialSystems.Elimination.StationarityParameterDegree
import SchubertSandwich.PolynomialSystems.Elimination.ProjectedChartTests

/-! # The finite addresses of the projected sampling family -/

namespace PolynomialSystems

open MvPolynomial

/-- The degree of the gradient after adding the active constraints and two parameters. -/
abbrev sampleEquationDegree (n d : ℕ) : ℕ := 2 * d * (1 + (n + 1)) - 1

/-- The bound on the number of projective factors, counted with multiplicity. -/
abbrev sampleFactorBound (n d : ℕ) : ℕ := (sampleEquationDegree n d) ^ (n + 1)

/-- One shape chooses the active rows, the three coefficient readouts, the
direction in the moment curve, and the order of the Taylor chart. -/
structure SamplingShape (m n d : ℕ) where
  /-- The active sign-test rows. -/
  rows : Fin (n + 1) → Option (LiftedSignTest (Fin m))
  /-- The coefficient index in the outer resultant. -/
  outerOrder : Fin (resultantMatrixBound (n + 1) (sampleEquationDegree n d) + 1)
  /-- The coefficient index in the inner resultant. -/
  innerOrder : Fin (resultantMatrixBound (n + 1) (sampleEquationDegree n d) * (2 * (n + 2)) + 1)
  /-- The coefficient index for the lift. -/
  liftOrder : Fin (sampleFactorBound n d + 1)
  /-- The chosen moment-curve direction. -/
  direction : Fin (n * sampleFactorBound n d ^ 2 + 1)
  /-- The Taylor order of the chart. -/
  chartOrder : Fin (sampleFactorBound n d)

variable {K : Type*} [CommRing K] {m n d : ℕ}

/-- The underlying projected coefficient before one direction is substituted. -/
noncomputable def sampleResultantCoefficient (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) : MvPolynomial (Option (Fin n)) K :=
  let G := finiteLiftedSignTest g
  let a : Option (LiftedSignTest (Fin m)) → K := fun i => samplingRowValue i
  let f := diagonalMomentConstraint d (a none)
  let q : MvPolynomial (Fin (n + 1)) K := negativePurePowers (2 * d * (1 + (n + 1)))
  projectedGradientCoefficient (deformedStationarityLine f G (a ∘ some) d (addressedActiveSet
    s.rows)) q
    (sampleEquationDegree n d) s.outerOrder s.innerOrder s.liftOrder

/-- The coefficient family can be constructed before specializing base variables. -/
theorem map_sampleResultantCoefficient {L : Type*} [CommRing L] (φ : K →+* L)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) :
    map φ (sampleResultantCoefficient g s) = sampleResultantCoefficient (fun i => map φ (g i)) s
      := by
  simp only [sampleResultantCoefficient, map_projectedGradientCoefficient,
    map_deformedStationarityLine,
    map_diagonalMomentConstraint, map_negativePurePowers, map_finiteLiftedSignTest,
      Function.comp_def, map_natCast]

/-- The sample parameter is a root of this projected univariate polynomial. -/
noncomputable def sampleParameterPolynomial (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) : Polynomial K :=
  projectToUnivariate (momentDirection s.direction.val) (sampleResultantCoefficient g s)

/-- Chart denominator and numerators for this projected sample. -/
noncomputable def sampleChartCoordinates (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) (i : Option (Fin n)) : Polynomial K :=
  projectedChart (sampleResultantCoefficient g s) s.direction.val s.chartOrder.val i

/-- The test for one of the original polynomials in the sample's chart. -/
noncomputable def sampleChartTest (g : Fin m → MvPolynomial (Fin n) K)
    (s : SamplingShape m n d) (i : Fin m) : Polynomial K :=
  chartSignPolynomial (g i) d (sampleChartCoordinates g s)

/-- The parameter polynomial commutes with mapping its coefficient ring. -/
theorem map_sampleParameterPolynomial {L : Type*} [CommRing L] (φ : K →+* L)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) :
    (sampleParameterPolynomial g s).map φ = sampleParameterPolynomial (fun i => map φ (g i)) s := by
  have h : φ ∘ momentDirection (K := K) (n := n) s.direction.val = momentDirection (K := L)
    s.direction.val := by
    funext i
    simp only [Function.comp_apply, momentDirection, map_pow, map_natCast]
  rw [sampleParameterPolynomial, map_projectToUnivariate, h, map_sampleResultantCoefficient]
  rfl

/-- The numerator and denominator polynomials commute with mapping their coefficient ring. -/
theorem map_sampleChartCoordinates {L : Type*} [CommRing L] (φ : K →+* L)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) (i : Option (Fin n)) :
    (sampleChartCoordinates g s i).map φ = sampleChartCoordinates (fun i => map φ (g i)) s i := by
  rw [sampleChartCoordinates, map_projectedChart, map_sampleResultantCoefficient]
  rfl

/-- A homogenized chart test commutes with mapping its coefficient ring. -/
theorem map_sampleChartTest {L : Type*} [CommRing L] (φ : K →+* L)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d) (i : Fin m) :
    (sampleChartTest g s i).map φ = sampleChartTest (fun i => map φ (g i)) s i := by
  rw [sampleChartTest, map_chartSignPolynomial, sampleChartTest]
  simp_rw [map_sampleChartCoordinates]

end PolynomialSystems
