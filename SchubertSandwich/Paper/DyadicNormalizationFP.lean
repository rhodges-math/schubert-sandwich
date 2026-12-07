import SchubertSandwich.CompactIncidence.DyadicPeriodicity
import SchubertSandwich.LinearProgramming.Vectors.Loop

/-!
# Polynomial-time exact normalization of periodic dyadic angles

The sole geometric normalization algorithm preserves the radial prefix and applies positive
Euclidean remainder to angular numerators. The original dyadic denominator is retained.
-/

namespace Sandwich

open CompactIncidence Complexity LinearProgramming

/-- The sole scalar normalization step is polynomial-time on fitting signed numerators. -/
theorem dyadicNormalizeInteger_wordFn {radial : List Bool → Prop} [DecidablePred radial]
    {E W : List Bool → ℕ} {P : List Bool → ℤ}
    (hradial : FPPred radial) (hE : UnaryFn E) (hW : UnaryFn W) (hp : WordFn W P)
    (hfit : ∀ z, Fits (W z) (P z)) (hwidth : ∀ z, E z + 2 ≤ W z) :
    WordFn W fun z => dyadicNormalizeInteger (radial z) (E z) (P z) := by
  have hden := (WordFn.const hW 2).pow hE
  have hdenfit (z : List Bool) : Fits (W z) ((2 : ℤ) ^ E z) :=
    fits_of_abs_le_two_pow (by rw [abs_of_nonneg (by positivity)]) (hwidth z)
  have hmod := hp.emod_of_pos hden hfit hdenfit (fun _ => by positivity)
  exact WordFn.ite hradial hp hmod

end Sandwich
