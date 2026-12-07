import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.BlockDegree
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.OrdinalDirectory
import SchubertSandwich.PolynomialSystems.DecoderEncoding.BinaryWidth

/-! # Compact numeric descriptions for augmented projection counts and degree caps -/

namespace RelativizedClasses.DirectoryNat

open Complexity PolynomialSystems

variable {m n d B : List Bool → ℕ}

/-- The support bound is logarithmic, so even its unary encoding is compact. -/
theorem sparseSturmSupport_unary {D : List Bool → ℕ} (hD : DirectoryNat D) :
    UnaryFn (fun x => sparseSturmSupport (D x)) := by
  let w := (UnaryFn.const 1).max hD.size_unary
  have h : UnaryFn (fun x => (D x).log2 + 1) := w.of_eq (fun x => (qeBinaryWidth_eq (D x)).symm)
  have hLog := h.sub (.const 1)
  refine ((UnaryFn.const 2).mul ((UnaryFn.const 1).max hLog)).of_eq ?_
  intro x
  simp only [sparseSturmSupport, Nat.add_sub_cancel, Nat.log2_eq_log_two]

/-- The exponent needed to address a chart's Tarski tests is computable in unary. -/
theorem samplingTarskiAddressExponent_unary (hn : UnaryFn n) (hd : DirectoryNat d) :
    UnaryFn (fun x => samplingTarskiAddressExponent (n x) (d x)) := by
  let D := sampleFactorBound_field hn hd
  let K := ofUnary (sparseSturmSupport_unary D)
  let G := D.add (K.mul ((constant 2).mul (sampleTestDegreeBound_field hn hd)))
  refine (((UnaryFn.const 1).max G.size_unary).add (.const 1)).of_eq ?_
  intro x
  change Max.max 1 (samplingTarskiDegreeBound (n x) (d x)).size + 1 = _
  rw [← qeBinaryWidth_eq, samplingTarskiAddressExponent]

/-- The size of the chart-by-query-by-site projection space is computable in binary in polynomial
time. -/
theorem sparseProjectionOrdinal_size (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d) :
    DirectoryNat (fun x => (sparseProjectionOrdinal (m x) (n x) (d x)).size) := by
  let D := sampleFactorBound_field hn hd
  let K := sparseSturmSupport_unary D
  let C := (D.add (constant 1)).add (hm.add (constant 2))
  let queryCount := (((constant 2).mul C).add (constant 1)).powUnary K
  let cap := twoPow (samplingTarskiAddressExponent_unary hn hd)
  let sites := ((cap.powUnary (.const 8)).mul (constant 2)).mul
    ((cap.powUnary (.const 2)).mul ((constant 13).mul ((cap.powUnary (.const 3)).mul (constant 2))))
  exact (samplingShapeOrdinal_size hm hn hd |>.mul (queryCount.mul sites)).congr fun x => by
    change _ = (samplingShapeOrdinal (m x) (n x) (d x)).size *
      (sparseSturmQueryCount (sparseProjectionTestCount (m x) (n x) (d x)) (sampleFactorBound
        (n x) (d x)) *
        (sturmProjectionSiteOrdinal (2 ^ samplingTarskiAddressExponent (n x) (d x))).size)
    rw [sturmProjectionSiteOrdinal_size, sparseProjectionTestCount, samplingSparseTestOrdinal_size]
    rfl

/-- The combined degree bound for original and Sturm projections is computable in polynomial
time. -/
theorem samplingAugmentedBaseDegree_field (hn : UnaryFn n) (hd : DirectoryNat d)
    (hB : DirectoryNat B) :
    DirectoryNat (fun x => samplingAugmentedBaseDegree (n x) (d x) (B x)) := by
  let D := sampleFactorBound_field hn hd
  let cap := twoPow (samplingTarskiAddressExponent_unary hn hd)
  let growth := (constant 2).mul ((cap.add (constant 2)).mul (((constant 2).mul cap).add
    (constant 1)))
  let test := hB.add ((hd.add (constant 1)).mul (sampleBaseDegreeBound_field hn hd hB))
  let sparse := (ofUnary (sparseSturmSupport_unary D)).mul ((constant 2).mul test)
  exact (samplingProjectionBaseDegree_field hn hd hB).max ((growth.powUnary (.const 4)).mul sparse)

end RelativizedClasses.DirectoryNat
