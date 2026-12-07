import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityWords
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.OrdinalDirectory

/-! # Compact shape computations for the stationarity and chart widths -/

namespace RelativizedClasses.DirectoryNat

open PolynomialSystems Complexity

private theorem stationarityRowBits {n t L W : List Bool → ℕ}
    (hn : UnaryFn n) (ht : UnaryFn t) (hL : UnaryFn L) (hW : DirectoryNat W) :
    DirectoryNat (fun x => samplingStationarityRowBits (n x) (t x) (L x) (W x)) := by
  let N := (ofUnary hn).add (.constant 1)
  let T := ofUnary ht
  let l := ofUnary hL
  let interior := (T.add ((l.add (.constant 4)).mul N)).add (.constant 1)
  let factor := ((constant 3).add interior).add (.constant 1)
  exact (hW.add (.constant 1)).mul factor

private theorem stationarityGramEntryBits {n d rowBits : List Bool → ℕ}
    (hn : UnaryFn n) (hd : DirectoryNat d) (hw : DirectoryNat rowBits) :
    DirectoryNat (fun x => (n x + 1) + ((d x + 1 + rowBits x) + (d x + 1 + rowBits x)) + 1) := by
  let D := (hd.add (.constant 1)).add hw
  exact ((((ofUnary hn).add (.constant 1)).add (D.add D)).add (.constant 1))

/-- The stationarity Gram interpolation sample-height bound is computable from the compact chart
parameters. -/
theorem samplingStationaritySampleBits_field {n b d t L W base : List Bool → ℕ}
    (hn : UnaryFn n) (hv : UnaryFn b) (hd : DirectoryNat d)
    (ht : UnaryFn t) (hL : UnaryFn L) (hW : DirectoryNat W) (hb : DirectoryNat base) :
    DirectoryNat (fun x => samplingStationaritySampleBits (n x) (b x) (d x)
      (samplingStationarityRowBits (n x) (t x) (L x) (W x)) (base x)) :=
  sturmTaggedSampleBits_directory ((ofUnary hn).add (.constant 2))
    (stationarityGramEntryBits hn hd (stationarityRowBits hn ht hL hW))
    (hb.powUnary (((hn.add (.const 1)).add hv).add (.const 1)))

/-- The determinant interpolation width of the stationarity stage is computable in polynomial
time. -/
theorem samplingStationarityWidth_field {n b d t L W base : List Bool → ℕ}
    (hn : UnaryFn n) (hv : UnaryFn b) (hd : DirectoryNat d)
    (ht : UnaryFn t) (hL : UnaryFn L) (hW : DirectoryNat W) (hb : DirectoryNat base) :
    DirectoryNat (fun x => integerGridDeterminantWidth (base x ^ (n x + 1 + b x + 1))
      (samplingStationaritySampleBits (n x) (b x) (d x) (samplingStationarityRowBits
        (n x) (t x) (L x) (W x)) (base x))) :=
  sturmTaggedGridWidth_directory (hb.powUnary (((hn.add (.const 1)).add hv).add (.const 1)))
    (samplingStationaritySampleBits_field hn hv hd ht hL hW hb)

/-- The sample-height bound for the outer pencil interpolation is computable from the compact chart
fields. -/
theorem samplingOuterSampleBits_field {n b d t L W base : List Bool → ℕ}
    (hn : UnaryFn n) (hv : UnaryFn b) (hd : DirectoryNat d)
    (ht : UnaryFn t) (hL : UnaryFn L) (hW : DirectoryNat W) (hb : DirectoryNat base) :
    DirectoryNat (fun x => samplingOuterSampleBits (n x) (b x) (d x)
      (samplingStationarityRowBits (n x) (t x) (L x) (W x)) (base x)) := by
  let N := (ofUnary hn).add (.constant 2)
  let row := stationarityRowBits hn ht hL hW
  let entry := stationarityGramEntryBits hn hd row
  let gram := (N.mul N).add (entry.mul N)
  let squares := ((((ofUnary hn).add (.constant 1)).add row).add row)
  let flat := (gram.max squares).add (.constant 1)
  let D := N.mul ((constant 2).mul (hd.add (.constant 1)))
  let matrix := resultantMatrixBound_field (hn.add (.const 1)) (sampleEquationDegree_field
    (ofUnary hn) hd)
  exact sturmTaggedSampleBits_directory matrix ((D.add flat).add (.constant 2))
    (hb.powUnary ((hn.add (.const 2)).add (hv.add (.const 2))))

/-- The required Hasse derivative operand width can be computed in polynomial time from the radix
and coefficient bounds. -/
theorem samplingChartHasseWidth_field {n d t L W base : List Bool → ℕ}
    (hn : UnaryFn n) (hd : DirectoryNat d) (ht : UnaryFn t) (hL : UnaryFn L)
    (hW : DirectoryNat W) (hb : DirectoryNat base) :
    DirectoryNat (fun x => samplingChartHasseWidth (n x) (d x) (base x)
      (samplingChartCoefficientBits (t x) (L x) (W x))) := by
  let H := ((((UnaryFn.const 2).mul ht).add hL).add (.const 4)).mul (ht.add (.const 1))
  let C := (hW.add (.constant 1)).mul (twoPow ((UnaryFn.const 64).mul H))
  let order := (sampleFactorBound_field hn hd).add (.constant 1)
  exact ((ofUnary order.size_unary).mul order).max (((ofUnary hb.size_unary).mul order).add C)

end RelativizedClasses.DirectoryNat
