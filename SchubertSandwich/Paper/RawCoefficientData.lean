import SchubertSandwich.Paper.SourceCenterFP
import SchubertSandwich.Paper.IntegerCoefficientFP
import SchubertSandwich.Paper.VerifierEncoding
import SchubertSandwich.Paper.PredicateScalars

/-!
# Integer coefficients on the verifier wire

The source index is read from the common witness prefix. A single exact rescaling clears the
coefficient, source-radius, affine-error and target-center denominators simultaneously.
-/

noncomputable section

namespace Sandwich

open Encodings Complexity LinearProgramming DyadicEvaluation CubeCovers

/-- Read an scalar numerator at the source center selected by the common witness. -/
def rawEntryNumerator (imag third : Bool) (z : List Bool) (component i j : ℕ) : ℤ :=
  sourceCenterEntryNumerator imag third (inputTriple (verifierData z))
    (inputAccuracy (verifierData z))
    (sourceIndexOfBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
      (verifierWitness z)) component i j

/-- Exponent of the exact common-denominator rescaling. -/
def rawCoefficientScaleExponent (z : List Bool) : ℕ :=
  sourcePrecision (inputRank (verifierData z)) (inputAccuracy (verifierData z)) -
    coordinateDimension (inputRank (verifierData z)) - 3

/-- One unscaled integer target coordinate from the requested value or derivative component. -/
def rawTargetCoefficientNumerator (z : List Bool) (component row : ℕ) : ℤ :=
  integerTargetNumerator (inputRank (verifierData z))
    (fun third => rawEntryNumerator false third z component)
    (fun third => rawEntryNumerator true third z component) row

/-- The integer target value at the common predicate denominator. -/
def rawCoefficientValue (z : List Bool) (row : ℕ) : ℤ :=
  (2 : ℤ) ^ rawCoefficientScaleExponent z * rawTargetCoefficientNumerator z 0 row

/-- The integer Jacobian at the common predicate denominator. -/
def rawCoefficientMatrix (z : List Bool) (row col : ℕ) : ℤ :=
  (2 : ℤ) ^ rawCoefficientScaleExponent z *
    rawTargetCoefficientNumerator z (col + 1) row

/-- The integer branch marker at the common predicate denominator. -/
def rawCoefficientMarker (z : List Bool) : ℤ :=
  (2 : ℤ) ^ rawCoefficientScaleExponent z *
    integerTraceMarkerNumerator (inputRank (verifierData z))
      (evaluationPrecision (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
      (fun third => rawEntryNumerator false third z 0)

/-- Interpret the three integer outputs in the sole rational coefficient record. -/
def rawCoefficientData (z : List Bool) :
    RationalAffineData (coordinateDimension (inputRank (verifierData z))) :=
  RationalAffineData.ofIntegerData
    (predicateDenominator (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
    (fun i j => rawCoefficientMatrix z i.val j.val)
    (fun i => rawCoefficientValue z i.val) (rawCoefficientMarker z)

/-- The raw integer outputs interpret exactly the existing source-center coefficient producer. -/
theorem rawCoefficientData_eq_sourceCenter (z : List Bool) :
    rawCoefficientData z = sourceCenterCoefficientData (inputTriple (verifierData z))
      (inputAccuracy (verifierData z))
      (sourceIndexOfBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
        (verifierWitness z)) := by
  symm
  have h := rationalCoefficientData.integer_rescale
    (inputRank (verifierData z))
    (evaluationPrecision (inputRank (verifierData z)) (inputAccuracy (verifierData z)))
    (fun third => rawEntryNumerator false third z 0)
    (fun third => rawEntryNumerator true third z 0)
    (fun col third => rawEntryNumerator false third z (col + 1))
    (fun col third => rawEntryNumerator true third z (col + 1))
    ((2 : ℤ) ^ rawCoefficientScaleExponent z) (by positivity)
  have hden : (2 : ℤ) ^ rawCoefficientScaleExponent z *
      2 ^ (evaluationPrecision (inputRank (verifierData z))
        (inputAccuracy (verifierData z)) + 2) =
      (predicateDenominator (inputRank (verifierData z))
        (inputAccuracy (verifierData z)) : ℤ) := by
    rw [predicateDenominator_eq_rescale, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, mul_comm]
    rfl
  rw [hden] at h
  exact h

end Sandwich
