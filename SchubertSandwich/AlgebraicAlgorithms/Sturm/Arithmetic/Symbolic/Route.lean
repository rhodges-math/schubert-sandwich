import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Matrix
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DeterminantCircuit
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.Gate

/-! # Uniform wiring for tagged polynomial Sturm determinants -/

namespace RelativizedClasses

open Complexity PolynomialSystems PolynomialSystems.SturmMatrixTag

/-- Store the left and right coefficient banks consecutively. A coefficient
decodes as zero if its power is beyond the bank. -/
def sturmEntryGate (t : SturmMatrixTag) (slot count width row col bit : ℕ) : AddressedGate :=
  match t.entry slot row col with
  | .zero => .constant false
  | .one => .constant (decide (bit = 0))
  | .left k => if k < count then .copy (k * width + bit) else .constant false
  | .right k => if k < count then .copy ((count + k) * width + bit) else .constant false

/-- The active matrix order has a compact directory. -/
theorem sturmMatrixOrder_directory {t : List Bool → SturmMatrixTag}
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hm : DirectoryNat (fun x => (t x).leftDegree))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate)) :
    DirectoryNat fun x => (t x).order :=
  DirectoryNat.branch hQ ((hm.sub hn).add (.constant 1)) ((hn.sub hj).add (hm.sub hj))

/-- Entry selection needs only arithmetic on the explicit shape and address. -/
theorem sturmEntryGate_directory {t : List Bool → SturmMatrixTag}
    {slot count width row col bit : List Bool → ℕ}
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate))
    (hs : DirectoryNat slot) (hcount : DirectoryNat count) (hw : DirectoryNat width)
    (hr : DirectoryNat row) (hc : DirectoryNat col) (hb : DirectoryNat bit) :
    DirectoryGate (fun x => sturmEntryGate (t x) (slot x) (count x) (width x) (row x) (col x)
      (bit x)) := by
  let zero := DirectoryGate.constant false
  let one := DirectoryGate.test (hb.eq (DirectoryNat.constant 0))
  let readLeft := fun {f : List Bool → ℕ} (hf : DirectoryNat f) =>
    DirectoryGate.branch (hf.lt hcount) (.copy ((hf.mul hw).add hb)) zero
  let readRight := fun {f : List Bool → ℕ} (hf : DirectoryNat f) =>
    DirectoryGate.branch (hf.lt hcount) (.copy (((hcount.add hf).mul hw).add hb)) zero
  let high := hn.add hr
  let deg := hj.add hr
  let block := hn.sub hj
  let off := hc.sub block
  let rhs := DirectoryGate.branch hQ (readLeft high)
    (DirectoryGate.branch (hr.eq (.constant 0)) one zero)
  let quotient := DirectoryGate.branch (hc.le high) (readRight (high.sub hc)) zero
  let sylvester := DirectoryGate.branch (hc.lt block)
    (DirectoryGate.branch (hc.le deg) (readLeft (deg.sub hc)) zero)
    (DirectoryGate.branch (off.le deg) (readRight (deg.sub off)) zero)
  have h := DirectoryGate.branch (hc.eq hs) rhs (DirectoryGate.branch hQ quotient sylvester)
  apply h.equal
  intro x
  unfold sturmEntryGate SturmMatrixTag.entry SturmMatrixTag.rhs SturmMatrixTag.shifted
  split_ifs <;> simp [*]

/-- The physical determinant loads one padded block per matrix cell. -/
def sturmDeterminantRoute (q : ℕ) (t : SturmMatrixTag) (slot count wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := N * N
  let stride := (integerPolynomialGrid q).width
  let row := wire / stride / N
  let col := wire / stride % N
  let bit := wire % stride
  if bit < W then
    if row < t.order ∧ col < t.order then sturmEntryGate t slot count W row col bit
    else .constant (decide (row = col ∧ bit = 0))
  else .constant false

/-- The route that loads a tagged determinant matrix from packed coefficients is polynomial-time
computable. -/
theorem sturmDeterminantRoute_directory {q slot count wire : List Bool → ℕ}
    {t : List Bool → SturmMatrixTag} (hq : UnaryFn q)
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hm : DirectoryNat (fun x => (t x).leftDegree))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate))
    (hs : DirectoryNat slot) (hc : DirectoryNat count) (hi : DirectoryNat wire) :
    DirectoryGate (fun x => sturmDeterminantRoute (q x) (t x) (slot x) (count x) (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let stride := (integerPolynomialGridDirectory hq).width
  let order := sturmMatrixOrder_directory hQ hm hn hj
  let row := (hi.div stride).div N
  let col := (hi.div stride).mod N
  let bit := hi.mod stride
  exact .branch (bit.lt W)
    (.branch ((row.lt order).and (col.lt order))
      (sturmEntryGate_directory hQ hn hj hs hc W row col bit)
      (.test ((row.eq col).and (bit.eq (.constant 0)))))
    (.constant false)

/-- An unchanged or replaced column uses the same polynomial determinant circuit. -/
abbrev sturmDeterminantSchedule (q : ℕ) (t : SturmMatrixTag)
    (slot count exponentCount interpolationWidth : ℕ) : LayerSchedule :=
  (bitSource ((2 * count) * (2 ^ q * 2 ^ q))).routeInto
    (polynomialDeterminantSchedule q t.order exponentCount interpolationWidth)
    (sturmDeterminantRoute q t slot count)

/-- A tagged determinant schedule has a polynomial-time directory on the compact matrix and
interpolation fields. -/
theorem sturmDeterminantDirectory {q slot count exponentCount interpolationWidth : List Bool → ℕ}
    {t : List Bool → SturmMatrixTag} (hq : UnaryFn q)
    (hQ : FPPred (fun x => (t x).quotient = true))
    (hm : DirectoryNat (fun x => (t x).leftDegree))
    (hn : DirectoryNat (fun x => (t x).rightDegree))
    (hj : DirectoryNat (fun x => (t x).candidate))
    (hs : DirectoryNat slot) (hc : DirectoryNat count) (he : DirectoryNat exponentCount)
    (hw : DirectoryNat interpolationWidth) :
    LayerDirectory (fun x => sturmDeterminantSchedule (q x) (t x) (slot x) (count x)
      (exponentCount x) (interpolationWidth x)) := by
  let N := DirectoryNat.twoPow hq
  let order := sturmMatrixOrder_directory hQ hm hn hj
  let inputWidth := ((DirectoryNat.constant 2).mul hc).mul (N.mul N)
  apply (LayerDirectory.source inputWidth).routeInto (polynomialDeterminantDirectory hq order he hw)
  intro shape layer wire hshape _ hwire
  exact sturmDeterminantRoute_directory (hq.comp hshape) (hQ.comp hshape) (hm.comp hshape)
    (hn.comp hshape) (hj.comp hshape) (hs.comp hshape) (hc.comp hshape) hwire

end RelativizedClasses
