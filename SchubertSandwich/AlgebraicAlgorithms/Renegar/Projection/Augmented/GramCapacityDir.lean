import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.GramCapacityShape
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.OrdinalDirectory

/-! # Compact descriptions of the original Gram interpolation widths -/

namespace RelativizedClasses.DirectoryNat

open PolynomialSystems Complexity

/-- The bit budget uses only the compact shape and coefficient-size fields. -/
theorem samplingOriginalGramSampleBits_field {n b d t L W base : List Bool → ℕ}
    (hn : UnaryFn n) (hv : UnaryFn b) (hd : DirectoryNat d)
    (ht : UnaryFn t) (hL : UnaryFn L) (hW : DirectoryNat W) (hb : DirectoryNat base) :
    DirectoryNat (fun x => samplingOriginalGramSampleBits (n x) (b x) (d x) (t x) (L x) (W x)
      (base x)) := by
  let H := ((((UnaryFn.const 2).mul ht).add hL).add (.const 4)).mul (ht.add (.const 1))
  let C := (sampleFactorBound_field hn hd).add (sampleTestDegreeBound_field hn hd)
  let U := (hW.add (.constant 1)).mul (twoPow ((UnaryFn.const 64).mul H))
  let I := ((constant 2).mul (ofUnary H)).add (.constant 1)
  let E := (I.add ((constant 2).mul U)).add (.constant 1)
  exact sturmTaggedSampleBits_directory C E (hb.powUnary (hv.add (.const 1)))

/-- The interpolation width of an original Gram projection can be computed in polynomial time from
its compact chart parameters. -/
theorem samplingOriginalGramWidth_field {n b d t L W base : List Bool → ℕ}
    (hn : UnaryFn n) (hv : UnaryFn b) (hd : DirectoryNat d)
    (ht : UnaryFn t) (hL : UnaryFn L) (hW : DirectoryNat W) (hb : DirectoryNat base) :
    DirectoryNat (fun x => integerGridDeterminantWidth (base x ^ (b x + 1))
      (samplingOriginalGramSampleBits (n x) (b x) (d x) (t x) (L x) (W x) (base x))) :=
  sturmTaggedGridWidth_directory (hb.powUnary (hv.add (.const 1)))
    (samplingOriginalGramSampleBits_field hn hv hd ht hL hW hb)

end RelativizedClasses.DirectoryNat
