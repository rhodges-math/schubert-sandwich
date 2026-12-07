import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Interface

/-! # The correctness clauses of the Tests and Factors interfaces at fixed `q r c m` -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

/-- The last clause of `NeffSelectionTests` at fixed `q r c`. -/
def SelectSpec (select : ℕ → ℕ → ℕ → ℕ → LayerSchedule) (budget : ℕ → ℕ → ℕ → ℕ → ℕ)
    (centerBits : ℕ → ℕ → ℕ → ℕ) (q r c : ℕ) : Prop :=
  ∀ d, ∃ (hL : (select q d r c).literalCount = scaledPolynomialRecordWidth q),
    (select q d r c).resultCount = neffSelectionWidth q ∧
    ∀ (b : NeffRecursionBudget) (rec : GaussianScaledPolynomial) (P : ℚ[X]) (w : ℕ),
      b.radiusBits = r → b.clearanceBits = c → 2 ≤ d → P.natDegree = d →
      rec.value = P.map (algebraMap ℚ GaussianRational) → rec.numerator.natDegree ≤ d →
      rec.FitsPrefix (d + 1) w → budget d r c w < 2 ^ q →
      ∃ out : Option (GaussianFraction × RationalNeffSplit),
        out.map Prod.snd = (b.atDegree d).select P ∧
        (∀ z s, out = some (z, s) →
          z.value = algebraMap ℚ GaussianRational s.center ∧ z.imag = 0) ∧
        (∀ z s, out = some (z, s) → z.Fits (centerBits d r c)) ∧
        ∀ j : Fin (neffSelectionWidth q),
          (select q d r c).contents (fun k => scaledPolynomialRecordBits rec (Fin.cast hL k))
            (select q d r c).depth j.val = neffSelectionBit (b.atDegree d) P out j

/-- The last clause of `NeffFactorStep` at fixed `q r c m`. -/
def FactorSpec (factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule)
    (budget : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (childBits : ℕ → ℕ → ℕ → ℕ → ℕ) (q r c m : ℕ) : Prop :=
  ∀ d k side, ∃ hL : (factor q d k r c m side).literalCount =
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
            (fun i => neffFactorInputs (q := q) rec (b.atDegree d) P (some (z, s)) (Fin.cast hL i))
            (factor q d k r c m side).depth j.val = scaledPolynomialRecordBits child j

end RelativizedClasses
