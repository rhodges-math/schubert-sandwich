import SchubertSandwich.AlgebraicAlgorithms.Algebra.UnaryExponentDirectory
import SchubertSandwich.PolynomialSystems.Elimination.ProjectionBaseDegree
import SchubertSandwich.PolynomialSystems.Elimination.SamplingOrdinals

/-! # Binary widths for projected sampling addresses -/

namespace RelativizedClasses.DirectoryNat

open Complexity PolynomialSystems

variable {n d B : List Bool → ℕ}

/-- Compute the equation degree using compact binary arithmetic. -/
theorem sampleEquationDegree_field (hn : DirectoryNat n) (hd : DirectoryNat d) :
    DirectoryNat (fun x => sampleEquationDegree (n x) (d x)) :=
  (((constant 2).mul hd).mul ((constant 1).add (hn.add (constant 1)))).sub (constant 1)

/-- The number of projective factors has polynomially many binary digits. -/
theorem sampleFactorBound_field (hn : UnaryFn n) (hd : DirectoryNat d) :
    DirectoryNat (fun x => sampleFactorBound (n x) (d x)) :=
  (sampleEquationDegree_field (.ofUnary hn) hd).powUnary (hn.add (.const 1))

/-- The matrix order is computed without constructing the exponent box. -/
theorem resultantMatrixBound_field (hn : UnaryFn n) (hd : DirectoryNat d) :
    DirectoryNat (fun x => resultantMatrixBound (n x) (d x)) :=
  (((.ofUnary hn : DirectoryNat n).mul (hd.sub (.constant 1))).add
    (.constant 2)).powUnary hn |>.congr fun x => by
      simp only [resultantMatrixBound, affineResultantDegree, Nat.add_assoc]

/-- Both the parameter and auxiliary coefficients have binary degree caps. -/
theorem sampleTestDegreeBound_field (hn : UnaryFn n) (hd : DirectoryNat d) :
    DirectoryNat (fun x => sampleTestDegreeBound (n x) (d x)) :=
  (sampleFactorBound_field hn hd).mul ((constant 1).max hd)

/-- The binary directory computes the degree bound for the base sampling polynomial. -/
theorem sampleBaseDegreeBound_field (hn : UnaryFn n) (hd : DirectoryNat d)
    (hB : DirectoryNat B) : DirectoryNat (fun x => sampleBaseDegreeBound (n x) (d x) (B x)) :=
  (resultantMatrixBound_field (hn.add (.const 1))
    (sampleEquationDegree_field (.ofUnary hn) hd)).mul
      (((ofUnary hn).add (constant 2)).mul ((constant 2).mul hB))

/-- The binary directory computes the degree bound for the sampling projection. -/
theorem samplingProjectionBaseDegree_field (hn : UnaryFn n) (hd : DirectoryNat d)
    (hB : DirectoryNat B) :
    DirectoryNat (fun x => samplingProjectionBaseDegree (n x) (d x) (B x)) :=
  let D := sampleFactorBound_field hn hd
  let T := sampleTestDegreeBound_field hn hd
  let C := hB.add ((hd.add (constant 1)).mul (sampleBaseDegreeBound_field hn hd hB))
  (((D.add T).add (constant 1))).mul ((constant 2).mul C)

/-- The binary directory computes the number of possible sampling row codes. -/
theorem samplingRowOrdinal_size {m : List Bool → ℕ} (hm : DirectoryNat m) :
    DirectoryNat (fun x => (samplingRowOrdinal (m x)).size) :=
  (((((constant 3).mul hm).add (constant 1)).mul (constant 2))).add (constant 1)

/-- The binary directory computes the number of sampling shapes. -/
theorem samplingShapeOrdinal_size {m : List Bool → ℕ} (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) : DirectoryNat (fun x => (samplingShapeOrdinal (m x) (n x) (d x)).size) :=
  let rows := (samplingRowOrdinal_size hm).powUnary (hn.add (.const 1))
  let N := resultantMatrixBound_field (hn.add (.const 1)) (sampleEquationDegree_field
    (.ofUnary hn) hd)
  let D := sampleFactorBound_field hn hd
  let o := N.add (constant 1)
  let a := (N.mul ((constant 2).mul ((ofUnary hn).add (constant 2)))).add (constant 1)
  let b := D.add (constant 1)
  let c := ((ofUnary hn).mul (D.pow 2)).add (constant 1)
  rows.mul (o.mul (a.mul (b.mul (c.mul D))))

/-- The binary directory computes the number of shape and coefficient address pairs. -/
theorem samplingProjectionOrdinal_size {m : List Bool → ℕ} (hm : DirectoryNat m) (hn : UnaryFn n)
    (hd : DirectoryNat d) :
    DirectoryNat (fun x => (samplingProjectionOrdinal (m x) (n x) (d x)).size) :=
  let A := (hm.add (constant 1)).add (constant 1)
  let D := sampleFactorBound_field hn hd
  let B := sampleTestDegreeBound_field hn hd
  let o := D.add (constant 1)
  let b := B.add (constant 1)
  let t := (D.add B).add (constant 1)
  (samplingShapeOrdinal_size hm hn hd).mul (o.add ((A.mul b).add (A.mul (o.mul (b.mul t)))))

end RelativizedClasses.DirectoryNat
