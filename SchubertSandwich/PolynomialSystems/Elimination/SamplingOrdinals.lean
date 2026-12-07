import SchubertSandwich.PolynomialSystems.Elimination.SamplingFamilyCardinality
import SchubertSandwich.PolynomialSystems.Elimination.FiniteOrdinal

/-! # The ordinal ordering of all projected constraints -/

namespace PolynomialSystems

open FiniteOrdinal

/-- Encode the optional active row, with the objective occupying slot zero. -/
def samplingRowOrdinal (m : ℕ) : FiniteOrdinal (Option (LiftedSignTest (Fin m))) :=
  option (prod (option (prod (fin 3) (fin m))) bit)

/-- The chart descriptor uses one product encoding of its six fields. -/
def samplingShapeOrdinal (m n d : ℕ) : FiniteOrdinal (SamplingShape m n d) :=
  let N := resultantMatrixBound (n + 1) (sampleEquationDegree n d)
  let D := sampleFactorBound n d
  comap samplingShapeTupleEquiv (prod (tuple (samplingRowOrdinal m) (n + 1))
    (prod (fin (N + 1)) (prod (fin (N * (2 * (n + 2)) + 1))
      (prod (fin (D + 1)) (prod (fin (n * D ^ 2 + 1)) (fin D))))))

/-- The test descriptor starts with its tag and then reads its bounded address. -/
def samplingProjectionAddressOrdinal (m n d : ℕ) : FiniteOrdinal (SamplingProjectionAddress m n d)
  :=
  let D := sampleFactorBound n d
  let B := sampleTestDegreeBound n d
  let A := option (option (fin m))
  comap samplingProjectionAddressTupleEquiv (sum (fin (D + 1))
    (sum (prod A (fin (B + 1))) (prod A (prod (fin (D + 1)) (prod (fin (B + 1)) (fin (D + B +
      1)))))))

/-- The two descriptors give one deterministic ordinal for a projection test. -/
def samplingProjectionOrdinal (m n d : ℕ) :
    FiniteOrdinal (SamplingShape m n d × SamplingProjectionAddress m n d) :=
  prod (samplingShapeOrdinal m n d) (samplingProjectionAddressOrdinal m n d)

end PolynomialSystems
