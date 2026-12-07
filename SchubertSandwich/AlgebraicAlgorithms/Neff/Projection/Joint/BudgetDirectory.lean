import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Joint.Budget
import SchubertSandwich.AlgebraicAlgorithms.Neff.Readout.WordBounds

/-! # Compact capacities and sharp fraction bounds for the joint arithmetic word -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The square degree cap is available on a compact address. -/
theorem neffProjectionDegreeCap_directory {degree : List Bool → ℕ} (hd : DirectoryNat degree) :
    DirectoryNat (fun x => neffProjectionDegreeCap (degree x)) := hd.mul hd

/-- The coordinate height exponent is a short binary integer even when the reserved word is long. -/
theorem neffJointCoordinateBits_directory (constant power : ℕ)
    {degree bits precision : List Bool → ℕ} (hd : DirectoryNat degree) (hw : DirectoryNat bits)
    (hp : DirectoryNat precision) :
    DirectoryNat (fun x => neffJointCoordinateBits constant power (degree x) (bits x)
      (precision x)) :=
  .twoPow (neffJointProjectionSplitBound_unary constant power hd (neffProjectionDegreeCap_directory
    hd) hw hp)

/-- The pair height is computed before choosing the common word width. -/
theorem neffJointPairBits_directory (constant power : ℕ)
    {degree bits precision : List Bool → ℕ} (hd : DirectoryNat degree) (hw : DirectoryNat bits)
    (hp : DirectoryNat precision) :
    DirectoryNat (fun x => neffJointPairBits constant power (degree x) (bits x) (precision x)) := by
  let hc := neffJointCoordinateBits_directory constant power hd hw hp
  exact (hc.add hc).add (.constant 1)

/-- The fixed-scale division capacity only needs arithmetic on compact binary widths. -/
theorem neffJointDivisionCapacity_directory {width : List Bool → ℕ} (hw : DirectoryNat width) :
    DirectoryNat (fun x => fixedScaleDivisionCapacity (width x + 1) (width x)) := by
  let step := hw.add (.constant 1)
  exact ((hw.add step).add (step.mul step)).add (.constant 3)

/-- Compute the interpolation grid and divider addresses from binary caps. -/
theorem neffJointInterpolationBudget_unary {degree bits : List Bool → ℕ}
    (hd : DirectoryNat degree) (hw : DirectoryNat bits) :
    UnaryFn (fun x => interpolationAddressBudget (neffJointInterpolationCount (degree x)).size
      (neffJointInterpolationSampleBits (degree x) (bits x))) := by
  let count := ((hd.add hd).mul hd).add (.constant 1)
  let sample := ((neffCoordinateWidth_directory hd hw).add count).add (count.pow 2)
  exact (((UnaryFn.const 6).mul count.size_unary).add (.const 7)).add
    ((UnaryFn.const 2).mul (sample.add (.constant 1)).size_unary)

/-- Each competing capacity has polynomial-length binary output on the compact packet. -/
theorem neffJointArithmeticCapacity_directory (constant power : ℕ)
    {degree bits precision : List Bool → ℕ} (hd : DirectoryNat degree) (hw : DirectoryNat bits)
    (hp : DirectoryNat precision) :
    DirectoryNat (fun x => neffJointArithmeticCapacity constant power (degree x) (bits x)
      (precision x)) := by
  let c := neffJointCoordinateBits_directory constant power hd hw hp
  let b := neffJointPairBits_directory constant power hd hw hp
  let w := b.add (hp.add (.constant 2))
  let p := neffProjectionDegreeCap_directory hd
  let T := neffJointThresholdBits_directory hd hw (neffDegrees_atCap_directory p)
  let H := (DirectoryNat.constant 2).mul
    ((((DirectoryNat.constant 3).mul hd).add hw).add (b.mul hd))
  let R := H.add ((DirectoryNat.constant 2).mul T) |>.add (.constant 2)
  exact ((((((DirectoryNat.constant 4).add c).add ((hd.add hd).add (.constant 2)))
    |>.add (p.add (.constant 1))).add ((hw.add hp).add (.constant 5))).add R)
    |>.add (neffJointDivisionCapacity_directory w)

/-- A single polynomial-time unary exponent selects the arithmetic word. -/
theorem neffJointArithmeticExponent_unary (constant power : ℕ)
    {degree bits precision : List Bool → ℕ} (hd : DirectoryNat degree) (hw : DirectoryNat bits)
    (hp : DirectoryNat precision) :
    UnaryFn (fun x => neffJointArithmeticExponent constant power (degree x) (bits x)
      (precision x)) :=
  (neffJointInterpolationBudget_unary hd hw).max
    (neffJointArithmeticCapacity_directory constant power hd hw hp).size_unary

/-- Signed old-width records keep their original coordinate height under widening. -/
theorem neffJointCoordinateFits {constant power degree bits precision q₀ : ℕ} {z : GaussianFraction}
    (hq₀ : q₀ ≤ neffJointProjectionSplitBound constant power degree
      (neffProjectionDegreeCap degree) bits precision)
    (hz : z.imag = 0 ∧ z.real.natAbs < 2 ^ (2 ^ q₀ - 1) ∧ z.denominator < 2 ^ (2 ^ q₀ - 1)) :
    z.Fits (neffJointCoordinateBits constant power degree bits precision) := by
  have hB : 2 ^ q₀ - 1 ≤ neffJointCoordinateBits constant power degree bits precision :=
    (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) hq₀)
  have hPow := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hB
  exact ⟨by simpa only [hz.1, Int.natAbs_zero, Nat.add_zero] using hz.2.1.le.trans hPow,
    hz.2.2.le.trans hPow⟩

/-- The common-denominator pair is bounded using the independent prior split width. -/
theorem neffJointPairFits {constant power degree bits precision : ℕ} {x y : GaussianFraction}
    (hx : x.Fits (neffJointCoordinateBits constant power degree bits precision))
    (hy : y.Fits (neffJointCoordinateBits constant power degree bits precision)) :
    (pairCoordinateFraction x.real y.real x.denominator y.denominator
      x.denominator_pos y.denominator_pos).Fits (neffJointPairBits constant power degree bits
        precision) :=
  GaussianFraction.pairCoordinateFraction_fits hx hy

end RelativizedClasses
