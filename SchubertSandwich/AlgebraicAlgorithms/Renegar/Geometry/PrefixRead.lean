import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.Profile
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.AugmentedAgreement
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.LiftBank.Prefix
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Core

/-! # The coefficient and truth schedules describe the same intermediate formula -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Wd (q : ℕ) := 2 ^ q * 2 ^ q

/-- Load an original formula tape at the literal positions of an arithmetic schedule. -/
abbrev renegarPrefixLiteralReads (A : LayerSchedule) (formula : RealQEFormula) (degree width
    : ℕ) : ℕ → Bool :=
  A.contents (fun i => ((formula.inputWord degree width)[i.val]?).getD false) A.depth

/-- Certifies a prefix's coefficient, metadata and truth reads and its formula semantics. -/
structure RenegarPrefixRead (formula : RealQEFormula) (degree width q base : ℕ)
    (A truth : LayerSchedule) (p : RenegarBlockParameters)
    {blocks : List RealBlock} (S : BlockState blocks) : Prop where
  describes : p.Describes S
  coefficients : SamplingLiftCoefficientReader q (renegarPrefixLiteralReads A formula degree width)
    (fun i => radixPolynomial base (S.polynomial i))
  retained : ∀ i : Fin (renegarImportRetained (formula.shape degree width)),
    renegarPrefixLiteralReads A formula degree width (S.tests * Wd q + i.val) =
      renegarRetainedBits formula degree width i
  signs : S.SignTruth (fun row => truth.contents
    (fun i => qeTruthInputBit row (renegarRetainedBits formula degree width) i.val) truth.depth 0)
  meaning : ∀ x, quantifyRealBlocks blocks S.truth x = formula.holds x

/-- Transport all prefix read invariants along equality of the remaining block lists. -/
theorem RenegarPrefixRead.cast {formula : RealQEFormula} {degree width q base : ℕ}
    {A truth : LayerSchedule} {p : RenegarBlockParameters} {blocks remaining : List RealBlock}
    {S : BlockState blocks} (h : RenegarPrefixRead formula degree width q base A truth p S)
    (e : blocks = remaining) : RenegarPrefixRead formula degree width q base A truth p (e ▸ S) := by
  cases e
  exact h

end RelativizedClasses
