import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.WeightedRationalPower
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionRecords

/-! # Load a polynomial and a Gaussian center into the homogeneous Taylor circuit -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The polynomial coefficients and its denominator precede the three center words. -/
noncomputable def taylorShiftInputs {q : ℕ} (p : GaussianScaledPolynomial) (a : GaussianFraction) :
    Fin (gaussianCoefficientCapacity q + 2 ^ q + 3 * 2 ^ q) → Bool :=
  (bitSource (gaussianCoefficientCapacity q + 2 ^ q)).carryInputs
    (polynomialWithDenominatorBits (p.numerator.map (gaussianWordReduction q)) p.denominator)
    (gaussianFractionRecordBits a)

/-- Read one homogeneous basis or original coefficient from the input record. -/
def taylorShiftBasisRoute (q slot wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let G := gaussianCoefficientCapacity q
  let j := wire % (n * n) / n
  let b := wire % n
  let center offset := G + n + (offset * n + b)
  if slot = 0 then
    if j = 0 then .copy (center (if n * n ≤ wire then 1 else 0))
    else if j = 1 ∧ wire < n * n then .copy (center 2)
    else .constant false
  else if slot = 1 then
    if wire < n then .copy (center 2) else .constant false
  else .copy wire

/-- The three basis prefixes are followed by the polynomial and center denominator words. -/
def taylorShiftLoad (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let G := gaussianCoefficientCapacity q
  if wire < 3 * G then taylorShiftBasisRoute q (wire / G) (wire % G)
  else
    let i := wire - 3 * G
    if i < n then .copy (G + i) else .copy (G + n + (2 * n + (i - n)))

/-- This circuit implements the exact translated numerator and homogeneous denominator. -/
abbrev taylorShiftSchedule (q degree : ℕ) : LayerSchedule :=
  (bitSource (gaussianCoefficientCapacity q + 2 ^ q + 3 * 2 ^ q)).routeInto
    (weightedRationalPower q degree) (taylorShiftLoad q)

/-- Each input is either an addressed word bit or a zero in the two basis arrays. -/
theorem taylorShiftDirectory {q degree : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat
    degree) :
    LayerDirectory (fun x => taylorShiftSchedule (q x) (degree x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let G := (c 2).mul (n.mul n)
  let T := (c 3).mul G
  apply (LayerDirectory.source ((G.add n).add ((c 3).mul n))).routeInto
    (weightedRationalPowerDirectory hq hd)
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let sq := w.mul w
  let g := G.comp hs
  let t := T.comp hs
  let slot := hw.div g
  let localBit := hw.mod g
  let j := (localBit.mod sq).div w
  let b := localBit.mod w
  let center := fun {offset : List Bool → ℕ} (h : DirectoryNat offset) => (g.add w).add
    ((h.mul w).add b)
  let img := DirectoryNat.branch (sq.le localBit) (c 1) (c 0)
  let i := hw.sub t
  let z := DirectoryGate.constant false
  exact .branch (hw.lt t)
    (.branch (slot.eq (c 0))
      (.branch (j.eq (c 0)) (.copy (center img))
        (.branch ((j.eq (c 1)).and (localBit.lt sq)) (.copy (center (c 2))) z))
      (.branch (slot.eq (c 1)) (.branch (localBit.lt w) (.copy (center (c 2))) z) (.copy localBit)))
    (.branch (i.lt w) (.copy (g.add i)) (.copy ((g.add w).add (((c 2).mul w).add (i.sub w)))))

end RelativizedClasses
