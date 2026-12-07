import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.AtomReads
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.ThomCompose
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.ThomRead

/-! # Attach the signed root-test polynomials to a chart packet -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial

/-- Denominator-first chart prefixes are the first port. -/
def chartMomentCoordinate (q slot bit : ℕ) : AddressedGate :=
  .copy (slot * (2 ^ q * 2 ^ q) + bit)

/-- The raw parameter follows the chart and original atoms. -/
def chartMomentParameter (q n m bit : ℕ) : AddressedGate :=
  .copy ((n + 1) * (2 ^ q * 2 ^ q) + m * (2 ^ q * 2 ^ q) + bit)

/-- The chart tests and sparse products share the same raw parameter polynomial. -/
abbrev chartMomentBank (source : LayerSchedule) (q t b m n d base : ℕ) : LayerSchedule :=
  let W := 2 ^ q * 2 ^ q
  let tests := samplingThomTestBank source q b m n d base
    (savedChartAtomGate q base n ((n + 1) * W)) (chartMomentCoordinate q) (chartMomentParameter
      q n m)
  samplingRootMomentProducts tests q t m n d (sampleFactorBound n d)

/-- The bank of chart test moments has a polynomial-time directory on the compact sampling
dimensions. -/
theorem chartMomentBank_directory {source : List Bool → LayerSchedule} (hs : LayerDirectory source)
    {q t b m n d base : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) (hb : UnaryFn b)
    (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d) (hBase : DirectoryNat base) :
    LayerDirectory (fun x => chartMomentBank (source x) (q x) (t x) (b x) (m x) (n x) (d x)
      (base x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let start := ((DirectoryNat.ofUnary hn).add (.constant 1)).mul W
  let saved := hm.mul W
  have hCoord : SamplingChartCoordDirectory (fun x => chartMomentCoordinate (q x)) := by
    intro shape coordinate bit hp hc hi
    exact .copy ((hc.mul (W.comp hp)).add hi)
  have hParam : DirectoryRouter (fun x _ bit => chartMomentParameter (q x) (n x) (m x) bit) := by
    intro shape layer wire hp _ hi
    exact .copy (((start.add saved).comp hp).add hi)
  let tests := samplingThomTestBank_directory (raw := fun x => savedChartAtomGate (q x)
    (base x) (n x)
      ((n x + 1) * (2 ^ q x * 2 ^ q x))) (coord := fun x => chartMomentCoordinate (q x))
    (parameter := fun x => chartMomentParameter (q x) (n x) (m x))
    hs hq hb hm hn hd hBase
    (savedChartAtomGate_directory hq hBase hn start) hCoord hParam
  exact samplingRootMomentProducts_directory tests hq ht hm hn hd
    (DirectoryNat.sampleFactorBound_field hn hd)

end RelativizedClasses
