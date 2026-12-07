import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.OrdinalProductRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.OrdinalDirectory

/-! # Compact chart fields of a sampling ordinal -/

namespace PolynomialSystems

open FiniteOrdinal

/-- The chart routing fields, with all row codes retained in one radix word. -/
structure SamplingShapeFields where
  /-- The radix word containing the chart row codes. -/
  rowsCode : ℕ
  /-- The order index for the outer deformation. -/
  outerOrder : ℕ
  /-- The order index for the inner deformation. -/
  innerOrder : ℕ
  /-- The order index for the lift. -/
  liftOrder : ℕ
  /-- The selected direction index. -/
  direction : ℕ
  /-- The order index within the selected chart. -/
  chartOrder : ℕ

/-- Read the six fields by successively removing the highest radix digit. -/
def readSamplingShapeFields (n d address : ℕ) : SamplingShapeFields :=
  let N := resultantMatrixBound (n + 1) (sampleEquationDegree n d)
  let D := sampleFactorBound n d
  let tailDirection := (n * D ^ 2 + 1) * D
  let tailLift := (D + 1) * tailDirection
  let tailInner := (N * (2 * (n + 2)) + 1) * tailLift
  let tailOuter := (N + 1) * tailInner
  let a := address % tailOuter
  let b := a % tailInner
  let c := b % tailLift
  let e := c % tailDirection
  ⟨address / tailOuter, a / tailInner, b / tailLift, c / tailDirection, e / D, e % D⟩

/-- The arithmetic directory uses precisely the chart ordinal's field order. -/
theorem readSamplingShapeFields_index {m n d : ℕ} (s : SamplingShape m n d) :
    readSamplingShapeFields n d ((samplingShapeOrdinal m n d).index s).val =
      ⟨((tuple (samplingRowOrdinal m) (n + 1)).index s.rows).val,
        s.outerOrder.val, s.innerOrder.val, s.liftOrder.val,
        s.direction.val, s.chartOrder.val⟩ := by
  let N := resultantMatrixBound (n + 1) (sampleEquationDegree n d)
  let D := sampleFactorBound n d
  let E := fin D
  let C := fin (n * D ^ 2 + 1)
  let L := fin (D + 1)
  let I := fin (N * (2 * (n + 2)) + 1)
  let O := fin (N + 1)
  let R := tuple (samplingRowOrdinal m) (n + 1)
  let tailDirection := C.prod E
  let tailLift := L.prod tailDirection
  let tailInner := I.prod tailLift
  let tailOuter := O.prod tailInner
  let tD := (s.direction, s.chartOrder)
  let tL := (s.liftOrder, tD)
  let tI := (s.innerOrder, tL)
  let tO := (s.outerOrder, tI)
  let k := ((samplingShapeOrdinal m n d).index s).val
  let a := k % tailOuter.size
  let b := a % tailInner.size
  let c := b % tailLift.size
  let e := c % tailDirection.size
  change SamplingShapeFields.mk (k / tailOuter.size) (a / tailInner.size)
    (b / tailLift.size) (c / tailDirection.size) (e / E.size) (e % E.size) = _
  have hr : k / tailOuter.size = (R.index s.rows).val :=
    prod_index_div_apply R tailOuter s.rows tO
  have ha : a = (tailOuter.index tO).val := prod_index_mod_apply R tailOuter s.rows tO
  have ho : a / tailInner.size = s.outerOrder.val := by
    rw [ha]
    exact prod_index_div_apply O tailInner s.outerOrder tI
  have hb : b = (tailInner.index tI).val := by
    change a % tailInner.size = _
    rw [ha]
    exact prod_index_mod_apply O tailInner s.outerOrder tI
  have hi : b / tailLift.size = s.innerOrder.val := by
    rw [hb]
    exact prod_index_div_apply I tailLift s.innerOrder tL
  have hc : c = (tailLift.index tL).val := by
    change b % tailLift.size = _
    rw [hb]
    exact prod_index_mod_apply I tailLift s.innerOrder tL
  have hl : c / tailDirection.size = s.liftOrder.val := by
    rw [hc]
    exact prod_index_div_apply L tailDirection s.liftOrder tD
  have he : e = (tailDirection.index tD).val := by
    change c % tailDirection.size = _
    rw [hc]
    exact prod_index_mod_apply L tailDirection s.liftOrder tD
  rw [hr, ho, hi, hl, he, prod_index_div_apply C E s.direction s.chartOrder,
    prod_index_mod_apply C E s.direction s.chartOrder]
  rfl

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Each chart address field is available in significant binary form. -/
structure SamplingShapeDirectory (f : List Bool → SamplingShapeFields) : Prop where
  rowsCode : DirectoryNat (fun x => (f x).rowsCode)
  outerOrder : DirectoryNat (fun x => (f x).outerOrder)
  innerOrder : DirectoryNat (fun x => (f x).innerOrder)
  liftOrder : DirectoryNat (fun x => (f x).liftOrder)
  direction : DirectoryNat (fun x => (f x).direction)
  chartOrder : DirectoryNat (fun x => (f x).chartOrder)

/-- A sampling shape address gives a directory for its chart indices and row code. -/
theorem readSamplingShapeFields_directory {n d address : List Bool → ℕ}
    (hn : UnaryFn n) (hd : DirectoryNat d) (hi : DirectoryNat address) :
    SamplingShapeDirectory (fun x => readSamplingShapeFields (n x) (d x) (address x)) :=
  let N := DirectoryNat.resultantMatrixBound_field (hn.add (.const 1))
    (DirectoryNat.sampleEquationDegree_field (.ofUnary hn) hd)
  let D := DirectoryNat.sampleFactorBound_field hn hd
  let td := (((DirectoryNat.ofUnary hn).mul (D.pow 2)).add (.constant 1)).mul D
  let tl := (D.add (.constant 1)).mul td
  let ti := ((N.mul ((.constant 2 : DirectoryNat fun _ => 2).mul
    ((.ofUnary hn : DirectoryNat n).add (.constant 2)))).add (.constant 1)).mul tl
  let tout := (N.add (.constant 1)).mul ti
  let a := hi.mod tout
  let b := a.mod ti
  let c := b.mod tl
  let e := c.mod td
  ⟨hi.div tout, a.div ti, b.div tl, c.div td, e.div D, e.mod D⟩

end RelativizedClasses
