import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestInterface
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.RecursionStep

/-! # Uniform contour factors

For a fixed node degree `d ≥ 2`, cone degree `k`, budget fields `r = radiusBits`,
`c = clearanceBits`, `m = matchingBits` and side, the schedule `factor q d k r c m side` reads the
node
record (`scaledPolynomialRecordWidth q` bits) followed by the Tests layer's selection output
(`neffSelectionWidth q` bits: found bit, center record, band word, cone words) and outputs the
record
of one side's child `(b.atDegree d).evaluateFactor P s side` in the boundary's
`scaledPolynomialRecordBits` format: numerators `t_j = ⌊2^prec * c_j⌋` for `j < k`, leading
numerator
`2^prec`, zero above `k`, denominator `2^prec` (`prec = (b.atDegree d).roundPrecision`).

Internally: the slope record from the band word, the contour moments
`m ↦ (b.atDegree d).evaluateMoment _ s side m` (`fractionSplitMomentSchedule` after
`momentNumeratorSchedule`) for `m ≤ k`, the Newton bank `newtonRoundedCoefficientSchedule` and the
record assembly.

Overflow: the only word hypothesis is `budget d r c m w < 2 ^ q`, where `w` bounds the node record
(`FitsPrefix (d + 1) w`) and the center record (`Fits w`); `budget` is polynomial. The output bound
`childBits d r c m` does not depend on `w`.
-/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

/-- The node record followed by the selection output. -/
noncomputable def neffFactorInputs {q : ℕ} (rec : GaussianScaledPolynomial) (B : NeffPanelBudget)
    (P : ℚ[X]) (out : Option (GaussianFraction × RationalNeffSplit))
    (i : Fin (scaledPolynomialRecordWidth q + neffSelectionWidth q)) : Bool :=
  if h : i.val < scaledPolynomialRecordWidth q then scaledPolynomialRecordBits rec ⟨i.val, h⟩
  else neffSelectionBit (q := q) B P out ⟨i.val - scaledPolynomialRecordWidth q, by omega⟩

/-- The Factors layer's deliverable: one side's child record of a split node at fixed degrees. -/
def NeffFactorStep : Prop :=
  ∃ (factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule)
    (budget : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (childBits : ℕ → ℕ → ℕ → ℕ → ℕ) (constant power : ℕ),
    (∀ {q d k r c m : List Bool → ℕ} (side : Bool), UnaryFn q → DirectoryNat d → DirectoryNat k →
      DirectoryNat r → DirectoryNat c → DirectoryNat m →
      LayerDirectory (fun x => factor (q x) (d x) (k x) (r x) (c x) (m x) side)) ∧
    (∀ {q d k r c m : List Bool → ℕ} (side : Bool), UnaryFn q → DirectoryNat d → DirectoryNat k →
      DirectoryNat r → DirectoryNat c → DirectoryNat m →
      UnaryFn (fun x => (factor (q x) (d x) (k x) (r x) (c x) (m x) side).depth)) ∧
    (∀ d r c m w, budget d r c m w ≤ constant * (d + r + c + m + w + 2) ^ power) ∧
    (∀ d r c m, childBits d r c m ≤ constant * (d + r + c + m + 2) ^ power) ∧
    ∀ q d k r c m side, ∃ hL : (factor q d k r c m side).literalCount =
        scaledPolynomialRecordWidth q + neffSelectionWidth q,
      (factor q d k r c m side).resultCount = scaledPolynomialRecordWidth q ∧
      ∀ (b : NeffRecursionBudget) (radius separation : ℝ) (rec : GaussianScaledPolynomial)
        (P : ℚ[X]) (w : ℕ) (s : RationalNeffSplit) (z : GaussianFraction),
        b.radiusBits = r → b.clearanceBits = c → b.matchingBits = m →
        b.Guard radius separation → b.Valid radius separation P → 2 ≤ d → P.natDegree = d →
        rec.value = P.map (algebraMap ℚ GaussianRational) → rec.numerator.natDegree ≤ d →
        rec.FitsPrefix (d + 1) w → (b.atDegree d).select P = some s →
        z.value = algebraMap ℚ GaussianRational s.center → z.imag = 0 → z.Fits w →
        k = (b.atDegree d).coneDegree (P.map (algebraMap ℚ GaussianRational)) s side →
        budget d r c m w < 2 ^ q →
        ∃ child : GaussianScaledPolynomial,
          child.value =
            ((b.atDegree d).evaluateFactor P s side).map (algebraMap ℚ GaussianRational) ∧
          (∀ j, (child.numerator.coeff j).im = 0) ∧ child.numerator.natDegree ≤ k ∧
          (∀ j, (child.numerator.coeff j).re.natAbs < 2 ^ childBits d r c m) ∧
          child.denominator < 2 ^ childBits d r c m ∧
          ∀ j : Fin (scaledPolynomialRecordWidth q),
            (factor q d k r c m side).contents
              (fun i => neffFactorInputs (q := q) rec (b.atDegree d) P (some (z, s))
                (Fin.cast hL i))
              (factor q d k r c m side).depth j.val = scaledPolynomialRecordBits child j

end RelativizedClasses
