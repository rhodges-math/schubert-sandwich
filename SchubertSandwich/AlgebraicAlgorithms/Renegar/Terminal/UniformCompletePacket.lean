import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedShape
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.PaddingResource

/-! # Bounds and input data for canonical Renegar packets -/

namespace Schubert

open Complexity PolynomialSystems

/-- One more padding stage gives the same expanded packet for a valid binary header. -/
theorem renegarCanonicalPacket_succ (limit : ℕ) (shape : RealQEShape) (within : shape.blocks.length
    ≤ limit) :
    qeExpandedShapeWord limit shape.wire = qeExpandedShapeWord (limit + 1) shape.wire := by
  unfold qeExpandedShapeWord
  rw [qeDecodedShape_wire shape limit within,
    qeDecodedShape_wire shape (limit + 1) (within.trans (Nat.le_succ _))]

/-- The expanded packet has length linear in the resource parameter at fixed block bound. -/
theorem renegarCanonicalPacket_length (formula : RealQEFormula) (degree width limit : ℕ)
    (within : formula.blocks.length ≤ limit) :
    let shape := formula.shape degree width
    let resource := formula.geometrySize degree + (width + 2).size + 2
    (qeExpandedShapeWord limit shape.wire).length ≤ (2 * (6 * limit + 20) + 2) * resource := by
  intro shape resource
  have raw : shape.wire.length ≤ (6 * limit + 20) * resource :=
    realQEFormula_shape_length formula degree width limit within
  have decoded : qeDecodedShape limit shape.wire = shape := qeDecodedShape_wire shape limit within
  rw [qeExpandedShapeWord, pair_length, List.length_replicate, decoded]
  change 2 * shape.wire.length + 2 + formula.geometrySize degree ≤ (2 * (6 * limit + 20) +
    2) * resource
  rw [Nat.add_mul, Nat.mul_assoc]
  have extra : 2 + formula.geometrySize degree ≤ 2 * resource := by unfold resource; omega
  have header := Nat.mul_le_mul_left 2 raw
  omega

/-- The padded address read agrees with the original word at every valid literal index. -/
theorem renegarCanonicalLiteralRead {n : ℕ} (literals : List Bool) (lengthEq : literals.length
    = n) :
    (fun j : Fin n => literals.get (Fin.cast lengthEq.symm j)) =
      (fun j : Fin n => (literals[j.val]?).getD false) := by
  funext j
  have hi : j.val < literals.length := (j.cast lengthEq.symm).isLt
  rw [List.getElem?_eq_getElem hi]
  rfl

end Schubert
