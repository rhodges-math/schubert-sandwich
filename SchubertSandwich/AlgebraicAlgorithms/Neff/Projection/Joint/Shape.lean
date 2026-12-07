import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.ComplexProjData
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Construction.Shape

/-! # Common precision for a joint pair of coordinate projection arms -/

namespace RelativizedClasses

open PolynomialSystems

/-- The two raw coordinate degrees and their separate normalized degrees. -/
structure NeffJointProjectionDegrees where
  /-- The degree of the raw real-coordinate projection. -/
  realDegree : ℕ
  /-- The degree of the normalized real-coordinate factor. -/
  realFactorDegree : ℕ
  /-- The degree of the raw imaginary-coordinate projection. -/
  imagDegree : ℕ
  /-- The degree of the normalized imaginary-coordinate factor. -/
  imagFactorDegree : ℕ

/-- A padded four-degree arm stays inside its projection degree cap. -/
def NeffJointProjectionDegrees.Bounded (d : NeffJointProjectionDegrees) (cap : ℕ) : Prop :=
  d.realDegree ≤ cap ∧ d.realFactorDegree ≤ cap ∧ d.imagDegree ≤ cap ∧
    d.imagFactorDegree ≤ cap

/-- A genuine arm has the degrees of its two projections and their squarefree factors. -/
def NeffJointProjectionDegrees.Matches (d : NeffJointProjectionDegrees) (p : Polynomial ℤ) : Prop :=
  d.realDegree = (neffCoordinateProjection p .real).natDegree ∧
    d.realFactorDegree = (neffProjectionFactor (neffCoordinateProjection p .real)).natDegree ∧
    d.imagDegree = (neffCoordinateProjection p .imag).natDegree ∧
    d.imagFactorDegree = (neffProjectionFactor (neffCoordinateProjection p .imag)).natDegree

/-- A projection's factor height depends on the raw degree, and separation on the factor degree. -/
def neffProjectionArmSeparationBits (projectedWidth degree normalized : ℕ) : ℕ :=
  integerRootSeparationBits normalized (integerMonicFactorCoefficientBits degree projectedWidth)

/-- Both arms use the weaker of their two projected-coordinate separation bounds. -/
def neffJointProjectionSeparationBits (degree width : ℕ) (d : NeffJointProjectionDegrees) : ℕ :=
  let W := neffCoordinateWidth degree width
  max (neffProjectionArmSeparationBits W d.realDegree d.realFactorDegree)
    (neffProjectionArmSeparationBits W d.imagDegree d.imagFactorDegree)

/-- The real and imaginary splits use this same guard precision. -/
def neffJointProjectionGuard (degree width precision : ℕ) (d : NeffJointProjectionDegrees) : ℕ :=
  coordinateGuardPrecision degree width (neffJointProjectionSeparationBits degree width d) precision

/-- The pairing radius is two to the negative of this exponent. -/
def neffJointProjectionThresholdBits (degree width : ℕ) (d : NeffJointProjectionDegrees) : ℕ :=
  (neffJointProjectionSeparationBits degree width d + 1) * degree

/-- The matching four-degree arm computes each of the three exact mathematical parameters. -/
theorem neffJointProjectionParameters_spec {p : Polynomial ℤ} {degree : ℕ}
    (hDegree : p.natDegree = degree) (width precision : ℕ) (d : NeffJointProjectionDegrees)
    (h : d.Matches p) :
    neffJointProjectionSeparationBits degree width d = neffCoordinateSeparationBits p width ∧
      neffJointProjectionGuard degree width precision d = neffCoordinateGuard p width precision ∧
      neffJointProjectionThresholdBits degree width d =
        (neffCoordinateSeparationBits p width + 1) * p.natDegree := by
  subst degree
  obtain ⟨hr, hrf, hi, hif⟩ := h
  have hSep : neffJointProjectionSeparationBits p.natDegree width d =
      neffCoordinateSeparationBits p width := by
    simp only [neffJointProjectionSeparationBits, neffProjectionArmSeparationBits,
      neffCoordinateSeparationBits, hr, hrf, hi, hif]
  exact ⟨hSep, by rw [neffJointProjectionGuard, neffCoordinateGuard, hSep],
    by rw [neffJointProjectionThresholdBits, hSep]⟩

/-- The dyadic radius used by the guarded pair test is exactly the radius. -/
theorem neffJointProjectionThreshold_spec {p : Polynomial ℤ} {degree : ℕ}
    (hDegree : p.natDegree = degree) (width : ℕ) (d : NeffJointProjectionDegrees)
    (h : d.Matches p) :
    (1 / 2 : ℚ) ^ neffJointProjectionThresholdBits degree width d =
      (((1 / 2 : ℚ) ^ neffCoordinateSeparationBits p width) / 2) ^ p.natDegree := by
  rw [(neffJointProjectionParameters_spec hDegree width 0 d h).2.2, pow_mul, pow_succ]
  simp only [div_eq_mul_inv, one_mul]

end RelativizedClasses
