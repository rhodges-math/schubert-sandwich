import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.ThomLayout
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.Layout
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.AtomInputs
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.OrdinalDirectory

/-! # The compact directory of the complete chart and derivative bank -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Use the ordinary test bank's parameter and append all the Thom orders of the sample. -/
abbrev samplingThomTestBank (source : LayerSchedule) (q b m n d base : ℕ)
    (raw : ℕ → ℕ → ℕ → ℕ → AddressedGate) (coord : ℕ → ℕ → AddressedGate)
    (parameter : ℕ → AddressedGate) : LayerSchedule :=
  let W := 2 ^ q * 2 ^ q
  let count := base ^ (b + 1)
  let atom := samplingChartAtomRoute q m (base ^ n) (base ^ b) base raw
  let B := samplingTestBank source q n count base d m atom coord parameter
  samplingThomBank B q count base (sampleFactorBound n d + 1) ((m + 3) * W) 0

/-- The test count and preserved register addresses have a compact directory. -/
theorem samplingThomTestBank_directory {source : List Bool → LayerSchedule}
    {q b m n d base : List Bool → ℕ}
    {raw : List Bool → ℕ → ℕ → ℕ → ℕ → AddressedGate}
    {coord : List Bool → ℕ → ℕ → AddressedGate} {parameter : List Bool → ℕ → AddressedGate}
    (hs : LayerDirectory source) (hq : UnaryFn q) (hb : UnaryFn b) (hm : DirectoryNat m)
    (hn : UnaryFn n) (hd : DirectoryNat d) (hBase : DirectoryNat base)
    (hRaw : SamplingChartRawDirectory raw) (hCoord : SamplingChartCoordDirectory coord)
    (hParam : DirectoryRouter (fun x _ wire => parameter x wire)) :
    LayerDirectory (fun x => samplingThomTestBank (source x) (q x) (b x) (m x) (n x) (d x)
      (base x) (raw x) (coord x) (parameter x)) := by
  let N := DirectoryNat.twoPow hq
  let count := hBase.powUnary (hb.add (.const 1))
  let orders := (DirectoryNat.sampleFactorBound_field hn hd).add (.constant 1)
  let retained := (hm.add (.constant 3)).mul (N.mul N)
  let atom (x : List Bool) := samplingChartAtomRoute (q x) (m x)
    (base x ^ n x) (base x ^ b x) (base x) (raw x)
  have hAtom : SamplingChartAtomDirectory atom :=
    samplingChartAtomRoute_directory hq hm (hBase.powUnary hn) (hBase.powUnary hb) hBase hRaw
  let bank := samplingTestBank_directory (atom := atom) (coord := coord) (parameter := parameter)
    hs hq hn count hBase hd hm hAtom hCoord hParam
  exact samplingThomBank_directory bank hq count hBase orders retained (.constant 0)

end RelativizedClasses
