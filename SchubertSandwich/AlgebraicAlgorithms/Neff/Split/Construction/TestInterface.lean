import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction2.TestSelect
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestLineRecord
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestLineMath
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.CertifiedFactor
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.RecursionBudget
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.MatrixWords

/-! # Uniform contour tests

## What the Node layer consumes: `NeffSelectionTests`

For a fixed node degree `d ≥ 2` and budget fields `r = radiusBits`, `c = clearanceBits`, a schedule
`select q d r c` reads the node record (`scaledPolynomialRecordWidth q` bits, the boundary's format,
real coefficients, degree `≤ d`, coefficients and denominator below `2 ^ w`) and outputs
`neffSelectionWidth q = 1 + 3 * 2 ^ q + 3 * 2 ^ q` bits:

* bit `0`: found (`B.select P ≠ none`, `B := b.atDegree d`);
* next `3 * 2 ^ q`: the record of a real fraction `z` with `z.value = s.center`;
* next `2 ^ q`: the band word `s.band`;
* next `2 * 2 ^ q`: the cone degree words `B.coneDegree (P.map _) s false`, `… true`
  (the cone counts at the mid slope, used by the Factors layer);

all zero when `B.select P = none`. The only overflow hypothesis is `budget d r c w < 2 ^ q` for a
polynomially bounded `budget` (discharged by the Node layer's word exponent). The selected center
record fits `centerBits d r c` (polynomial in `d, r, c`; needed by the Factors layer).

## The single remaining core: `NeffSturmCore`

Every test of the split step is a Boolean/small-integer combination of two side oracles on a segment
`[a, b]` (`rationalLineAvoidsRoots`, and `rationalContourVariation` at `t = 0, 1`), see
`rationalSplitBandPass`, `rationalSplitConeCount`, `rationalCenterClear`. Both reduce exactly to the
Sturm variation of an integer pair at `t = 0, 1`:

* the side record is `lineRecordSchedule q d` (exact, `TestLineRecord.lean`), whose numerator planes
  are `remainderPairBits` of the integer components `U, V` of `integerContourLine p a b d`;
* `rationalContourVariation p.value a.value b.value t` is the variation of
  `integerContourSturmPair U V` (`integerContourLine_variation`);
* `rationalLineAvoidsRoots p.value a.value b.value` reads an integer gcd representative `G` of `U,
V`
  at `0, 1` and the variation of `(G, G')` (`rationalLineAvoidsRoots_integer`, `TestLineMath.lean`).

`IntegerSturmUnitSchedule core budget` states the Sturm core: from `remainderPairBits P Q`
(degrees `≤ size`, coefficients `≤ 2 ^ bits` in absolute value) output the two words
`signVariation (orderedSturmSignList P Q t)`, `t = 0, 1`.
-/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-! ## The Sturm core -/

/-- Uniform Sturm variations at `t = 0` (words `0 .. 2^q-1`) and `t = 1` (next word) of an integer
pair loaded as `remainderPairBits P Q`. -/
structure IntegerSturmUnitSchedule (core : ℕ → ℕ → LayerSchedule) (budget : ℕ → ℕ → ℕ) : Prop where
  directory : ∀ {q size : List Bool → ℕ}, UnaryFn q → DirectoryNat size →
    LayerDirectory (fun x => core (q x) (size x))
  depth : ∀ {q size : List Bool → ℕ}, UnaryFn q → DirectoryNat size →
    UnaryFn (fun x => (core (q x) (size x)).depth)
  literal : ∀ q size, (core q size).literalCount = 2 * (2 ^ q * 2 ^ q)
  result : ∀ q size, 2 * 2 ^ q ≤ (core q size).resultCount
  eval : ∀ (q size bits : ℕ) (P Q : ℤ[X]), P.natDegree ≤ size → Q.natDegree ≤ size →
    size + 1 ≤ 2 ^ q → (∀ j, |P.coeff j| ≤ (2 : ℤ) ^ bits) → (∀ j, |Q.coeff j| ≤ (2 : ℤ) ^ bits) →
    budget size bits < 2 ^ q → ∀ (t : Fin 2) (bit : Fin (2 ^ q)),
      (core q size).contents (fun i => remainderPairBits (q := q) P Q (Fin.cast (literal q size) i))
        (core q size).depth (t.val * 2 ^ q + bit.val) =
        modularBit ((signVariation (orderedSturmSignList (P.map (Int.castRingHom ℚ))
          (Q.map (Int.castRingHom ℚ)) (t.val : ℚ)) : ℕ) : Word q) bit

/-- The Sturm core with a polynomial word budget. -/
def NeffSturmCore : Prop :=
  ∃ (core : ℕ → ℕ → LayerSchedule) (budget : ℕ → ℕ → ℕ) (constant power : ℕ),
    IntegerSturmUnitSchedule core budget ∧
      ∀ size bits, budget size bits ≤ constant * (size + bits + 2) ^ power

/-! ## The selection output consumed by the Node layer -/

/-- Found bit, center record, band word, two cone degree words. -/
abbrev neffSelectionWidth (q : ℕ) : ℕ := 1 + 3 * 2 ^ q + 3 * 2 ^ q

/-- The selection output bits for a selected `(center record, split)`; all zero for `none`. -/
noncomputable def neffSelectionBit {q : ℕ} (B : NeffPanelBudget) (P : ℚ[X])
    (out : Option (GaussianFraction × RationalNeffSplit)) (j : Fin (neffSelectionWidth q)) : Bool :=
  match out with
  | none => false
  | some (z, s) =>
    if h0 : j.val = 0 then true
    else if h : j.val < 1 + 3 * 2 ^ q then
      gaussianFractionRecordBits (q := q) z ⟨j.val - 1, by omega⟩
    else
      let k := j.val - (1 + 3 * 2 ^ q)
      let word : ℕ := if k < 2 ^ q then s.band
        else if k < 2 * 2 ^ q then B.coneDegree (P.map (algebraMap ℚ GaussianRational)) s false
        else B.coneDegree (P.map (algebraMap ℚ GaussianRational)) s true
      modularBit (word : Word q) ⟨k % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos q)⟩

/-- The Tests layer's deliverable: the selection part of one split step at a fixed degree. -/
def NeffSelectionTests : Prop :=
  ∃ (select : ℕ → ℕ → ℕ → ℕ → LayerSchedule) (budget : ℕ → ℕ → ℕ → ℕ → ℕ)
    (centerBits : ℕ → ℕ → ℕ → ℕ) (constant power : ℕ),
    (∀ {q d r c : List Bool → ℕ}, UnaryFn q → DirectoryNat d → DirectoryNat r → DirectoryNat c →
      LayerDirectory (fun x => select (q x) (d x) (r x) (c x))) ∧
    (∀ {q d r c : List Bool → ℕ}, UnaryFn q → DirectoryNat d → DirectoryNat r → DirectoryNat c →
      UnaryFn (fun x => (select (q x) (d x) (r x) (c x)).depth)) ∧
    (∀ d r c w, budget d r c w ≤ constant * (d + r + c + w + 2) ^ power) ∧
    (∀ d r c, centerBits d r c ≤ constant * (d + r + c + 2) ^ power) ∧
    ∀ q d r c, ∃ (hL : (select q d r c).literalCount = scaledPolynomialRecordWidth q),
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

end RelativizedClasses
