import SchubertSandwich.Paper.ConditionalTargetCharts
import SchubertSandwich.Paper.ConditionalTargetDigits
import SchubertSandwich.Encodings.BitstringLists
import SchubertSandwich.Encodings.IntEncode
import SchubertSandwich.Encodings.UnaryEncoding

/-! # Dyadic target and radius encoding -/

noncomputable section

namespace Sandwich

open Complexity Encodings
open scoped Classical

/-- The dyadic numerator vector and a positive dyadic exclusion radius. -/
structure TargetDyadicPair (d : ℕ) where
  /-- Signed numerators of the target coordinates. -/
  centerNum : Fin d → ℤ
  /-- The common dyadic denominator exponent of the target. -/
  centerExponent : ℕ
  /-- The exclusion radius numerator. -/
  radiusNum : ℕ
  /-- The dyadic denominator exponent of the radius. -/
  radiusExponent : ℕ

/-- The real point encoded by the common-denominator dyadic vector. -/
def TargetDyadicPair.center {d : ℕ} (p : TargetDyadicPair d) : Fin d → ℝ :=
  fun i => (p.centerNum i : ℝ) * targetRadix p.centerExponent

/-- The real radius encoded by the dyadic numerator and exponent. -/
def TargetDyadicPair.radius {d : ℕ} (p : TargetDyadicPair d) : ℝ :=
  (p.radiusNum : ℝ) * targetRadix p.radiusExponent

/-- The dyadic pair code stores the exponent as the bit length of its denominator minus one. -/
def TargetDyadicPair.code {d : ℕ} (p : TargetDyadicPair d) : List Bool :=
  pair (pair (unaryList p.centerExponent)
      (bitstringListCode (List.ofFn fun i => DataEncode.bitstringEncode (p.centerNum i))))
    (pair (unaryList p.radiusExponent) (DataEncode.bitstringEncode p.radiusNum))

end Sandwich
