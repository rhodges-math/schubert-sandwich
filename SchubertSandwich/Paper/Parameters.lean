import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! # Integer parameters for finite sampling

All precisions and bit lengths are natural-number functions. The source exponent
is the least one satisfying both the mesh inequalities and the description saving.
-/

namespace Sandwich

/-- The common real source and target coordinate dimension. -/
abbrev coordinateDimension (n : ℕ) : ℕ := 2 * (n * n)

/-- The maximum-norm derivative bound, (dK_0=10^6d^3). -/
def coverBound (n : ℕ) : ℕ := 10 ^ 6 * coordinateDimension n ^ 3

/-- The integer cap for the balanced Schubert coefficient. -/
def coefficientCap (n : ℕ) : ℕ := coordinateDimension n ^ coordinateDimension n

/-- The minimal number of bits encoding every coefficient-cap slot. -/
def slotBits (n : ℕ) : ℕ := Nat.clog 2 (coefficientCap n)

/-- Common integer coefficient for the three pivot-width bounds. -/
def slabWidthFactor (n : ℕ) : ℕ :=
  8 * coordinateDimension n * (coverBound n + 1) ^ 2

/-- Offset guard bits for a closed interval on the target grid. -/
def compressionOverhead (n : ℕ) : ℕ := Nat.clog 2 (2 * slabWidthFactor n)

/-- Three one-line permutations, with one-based entries in fixed-width fields. -/
def permutationFieldBits (n : ℕ) : ℕ := 3 * n * Nat.clog 2 (n + 1)

/-- The permutation, slot, row, sign, and offset guard fields of a description. -/
def descriptionOverhead (n : ℕ) : ℕ :=
  permutationFieldBits n + slotBits n + Nat.clog 2 (coordinateDimension n) + 1 +
    coordinateDimension n * compressionOverhead n

/-- The least exponent meeting the three dyadic source-mesh restrictions. -/
def meshBasePrecision (n : ℕ) : ℕ :=
  max 5 (max (Nat.clog 2 (100 * n))
    (Nat.clog 2 (1000 * coordinateDimension n * (coverBound n + 1))))

/-- The least exponent satisfying the mesh restrictions and the description bit saving. -/
def sourcePrecision (n s : ℕ) : ℕ :=
  max (meshBasePrecision n) (2 * (s + descriptionOverhead n +
    coordinateDimension n * (Nat.clog 2 (100 * n) - 1)))

/-- The common dyadic approximation and target-pixel exponent. -/
def targetPrecision (n s : ℕ) : ℕ := 3 * sourcePrecision n s

/-- Internal scalar precision for center data on a dyadic mesh. -/
def cubeEvaluationPrecision (n p : ℕ) : ℕ := 3 * p + coordinateDimension n + 4

/-- The requested Euclidean precision of the affine value and derivative. -/
def cubeAffinePrecision (n p : ℕ) : ℕ := 3 * p + Nat.clog 4 (coordinateDimension n)

/-- Component-evaluation guard bits cover derivative row sums and the marker trace. -/
def evaluationPrecision (n s : ℕ) : ℕ := cubeEvaluationPrecision n (sourcePrecision n s)

/-- The shared positive denominator for all exact cube-predicate scalar inputs. -/
def predicateDenominator (n s : ℕ) : ℕ := 2 ^ (targetPrecision n s + sourcePrecision n s + 3)

/-- The source half-mesh numerator at the common predicate denominator. -/
def predicateRadiusNum (n s : ℕ) : ℕ := 2 ^ (targetPrecision n s + 2)

/-- The exact affine-error numerator at the common predicate denominator. -/
def predicateErrorNum (n s : ℕ) : ℕ :=
  coverBound n * 2 ^ (targetPrecision n s - sourcePrecision n s + 1)

/-- The full-mesh conditioning-budget numerator at the common predicate denominator. -/
def predicateGoodNum (n s : ℕ) : ℕ :=
  2 ^ (sourcePrecision n s + 3) + coverBound n * 2 ^ (targetPrecision n s + 3)

/-- A target-coordinate numerator at the common predicate denominator, for any raw index. -/
def predicateTargetNum (n s k : ℕ) : ℤ :=
  -(2 : ℤ) ^ (targetPrecision n s + sourcePrecision n s + 3 - Nat.clog 2 (100 * n)) +
    (2 * (k : ℤ) + 1) * 2 ^ (sourcePrecision n s + 2)

/-- The exact number of target-grid seed bits. -/
def seedLength (n s : ℕ) : ℕ :=
  coordinateDimension n * (targetPrecision n s - (Nat.clog 2 (100 * n) - 1))

/-- A common witness contains a source cube index and one multiplicity slot. -/
def witnessLength (n s : ℕ) : ℕ :=
  coordinateDimension n * sourcePrecision n s + slotBits n

end Sandwich
