import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.Packing
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseNumerator

/-! # Pack the raw sample parameter and all projection tests -/

namespace RelativizedClasses

open Complexity

/-- The side prefix retains the raw parameter first and the denominator second. -/
def samplingTestHold (q : ℕ) (parameter : ℕ → AddressedGate) (coord : ℕ → ℕ → AddressedGate)
    (wire : ℕ) : AddressedGate :=
  let W := 2 ^ q * 2 ^ q
  if wire < W then parameter wire else coord 0 (wire - W)

/-- Form the homogenized sign polynomials while keeping the two additional inputs. -/
abbrev samplingTestChartFrame (source : LayerSchedule) (q n base degree : ℕ)
    (atom : ℕ → ℕ → ℕ → AddressedGate) (coord : ℕ → ℕ → AddressedGate)
    (parameter : ℕ → AddressedGate) : LayerSchedule :=
  let C := chartSubstitutionSchedule q n base degree
  source.routeInto (C.carryAlong (2 * (2 ^ q * 2 ^ q)))
    (C.carryRoute (samplingChartInputRoute q atom coord) (samplingTestHold q parameter coord))

/-- Differentiate only the retained parameter, keeping the preceding outputs. -/
abbrev samplingTestDerivativeFrame (frame : LayerSchedule) (q count base carried : ℕ)
    : LayerSchedule :=
  let D := chartHasseNumeratorSchedule q count base 1
  frame.routeInto (D.carryAlong (carried + 2 * (2 ^ q * 2 ^ q)))
    (D.carryRoute (fun i => .copy (carried + i)) AddressedGate.copy)

/-- The output rows are the parameter, its derivative, the denominator, and the original sign
tests. -/
def samplingTestGather (q chartWidth derivativeWidth wire : ℕ) : AddressedGate :=
  let W := 2 ^ q * 2 ^ q
  let row := wire / W
  let bit := wire % W
  if row = 0 then .copy (derivativeWidth + (chartWidth + bit))
  else if row = 1 then .copy bit
  else if row = 2 then .copy (derivativeWidth + (chartWidth + (W + bit)))
  else .copy (derivativeWidth + ((row - 3) * (densePolynomialSumBank q q).width + bit))

/-- Each test has a contiguous prefix in target ordinal order after the parameter. -/
abbrev samplingTestBank (source : LayerSchedule) (q n count base degree rows : ℕ)
    (atom : ℕ → ℕ → ℕ → AddressedGate) (coord : ℕ → ℕ → AddressedGate)
    (parameter : ℕ → AddressedGate) : LayerSchedule :=
  let C := chartSubstitutionSchedule q n base degree
  let D := chartHasseNumeratorSchedule q count base 1
  let before := samplingTestChartFrame source q n base degree atom coord parameter
  (samplingTestDerivativeFrame before q count base C.width).routeInto
    (bitSource ((rows + 3) * (2 ^ q * 2 ^ q))) (samplingTestGather q C.width D.width)

/-- The two arithmetic schedules and the final test order have a compact directory. -/
theorem samplingTestBank_directory {source : List Bool → LayerSchedule}
    {q n count base degree rows : List Bool → ℕ}
    {atom : List Bool → ℕ → ℕ → ℕ → AddressedGate} {coord : List Bool → ℕ → ℕ → AddressedGate}
    {parameter : List Bool → ℕ → AddressedGate}
    (hs : LayerDirectory source) (hq : UnaryFn q) (hn : UnaryFn n)
    (hc : DirectoryNat count) (hb : DirectoryNat base) (hd : DirectoryNat degree)
      (hr : DirectoryNat rows)
    (ha : SamplingChartAtomDirectory atom) (hCoord : SamplingChartCoordDirectory coord)
    (hP : DirectoryRouter (fun x _ wire => parameter x wire)) :
    LayerDirectory (fun x => samplingTestBank (source x) (q x) (n x) (count x) (base x) (degree x)
      (rows x) (atom x) (coord x) (parameter x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let saved := (DirectoryNat.constant 2).mul W
  let C := chartSubstitutionDirectory hq hn hb hd
  let D := chartHasseNumeratorSchedule_directory hq hc hb (.constant 1)
  have hHold : DirectoryRouter (fun x _ wire => samplingTestHold (q x) (parameter x) (coord
    x) wire) := by
    intro shape layer wire hp hl hw
    exact .branch (hw.lt (W.comp hp)) (hP hp hl hw) (hCoord hp (.constant 0) (hw.sub (W.comp hp)))
  let frame := hs.routeCarryAlong C saved
    (core := fun x => samplingChartInputRoute (q x) (atom x) (coord x))
    (hold := fun x => samplingTestHold (q x) (parameter x) (coord x))
    (samplingChartInputRoute_directory hq ha hCoord) hHold
  let both := frame.routeCarryAlong D (C.width.add saved)
    (core := fun x w => .copy ((chartSubstitutionSchedule (q x) (n x) (base x) (degree
      x)).width + w))
    (hold := fun _ => AddressedGate.copy)
    (fun hp _ hw => .copy ((C.width.comp hp).add hw)) (fun _ _ hw => .copy hw)
  apply both.routeInto (LayerDirectory.source ((hr.add (.constant 3)).mul W))
  intro shape _ wire hp _ hw
  let w := W.comp hp
  let row := hw.div w
  let bit := hw.mod w
  let c := C.width.comp hp
  let d := D.width.comp hp
  let step := (densePolynomialSumBankDirectory hq hq).width.comp hp
  exact .branch (row.eq (.constant 0)) (.copy (d.add (c.add bit)))
    (.branch (row.eq (.constant 1)) (.copy bit)
      (.branch (row.eq (.constant 2)) (.copy (d.add (c.add (w.add bit))))
        (.copy (d.add (((row.sub (.constant 3)).mul step).add bit)))))

end RelativizedClasses
