import SchubertSandwich.RealAlgebraicSets.Roadmaps.AlgebraicParameterSpecialization
import Mathlib.RingTheory.Algebraic.Basic

/-! # The normalized parameter of the sampling pencil -/

namespace RealAlgebraicSets

open Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- On dividing the enclosing deformation by the positive parameter,
the original polynomial has this coefficient. -/
noncomputable def normalizedSamplingParameter (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : InfinitesimalField K :=
  (1 - (boundedInfinitesimalParameter K).val) / (boundedInfinitesimalParameter K).val

end RealAlgebraicSets
