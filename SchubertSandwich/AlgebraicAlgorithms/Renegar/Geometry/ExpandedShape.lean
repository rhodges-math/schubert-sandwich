import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ShapeBinaryDecode
import Complexitylib.Classes.P.NatCodes

/-! # Unary geometry fields for the compact Renegar directory -/

namespace PolynomialSystems

open Complexity RelativizedClasses

/-- Carry the unchanged binary header with a unary allowance for its numeric geometry. -/
def qeExpandedShapeWord (limit : ℕ) (word : List Bool) : List Bool :=
  pair word (List.replicate (qeDecodedShape limit word).geometrySize true)

/-- Detect that every numeric geometry field has space to be exposed in unary. -/
def qeExpandedShapeFits (limit : ℕ) (packet : List Bool) : Prop :=
  (qeDecodedShape limit (pairFst packet)).geometrySize ≤ (pairSnd packet).length

/-- Check the size limit on a shape before expanding its header. -/
instance (limit : ℕ) : DecidablePred (qeExpandedShapeFits limit) :=
  fun packet => inferInstanceAs (Decidable (_ ≤ (pairSnd packet).length))

/-- A short or malformed workspace packet takes the fixed empty shape. -/
def qeExpandedShape (limit : ℕ) (packet : List Bool) : RealQEShape :=
  if qeExpandedShapeFits limit packet then qeDecodedShape limit (pairFst packet)
  else ⟨[], 0, 0, 0, 0⟩

/-- Correct expansion leaves the intended shape and coefficient width unchanged. -/
theorem qeExpandedShape_expanded (limit : ℕ) (word : List Bool) :
    qeExpandedShape limit (qeExpandedShapeWord limit word) = qeDecodedShape limit word := by
  have h : qeExpandedShapeFits limit (qeExpandedShapeWord limit word) := by
    simp only [qeExpandedShapeFits, qeExpandedShapeWord, pairFst_pair, pairSnd_pair,
      List.length_replicate, le_refl]
  unfold qeExpandedShape
  rw [ite_eq_left h, qeExpandedShapeWord, pairFst_pair]

/-- The test uses only the compact geometry count and the already given unary storage. -/
theorem qeExpandedShapeFits_fpPred (limit : ℕ) : FPPred (qeExpandedShapeFits limit) :=
  ((qeDecodedGeometry_directory limit).comp pairFst_mem_FP).le
    (DirectoryNat.ofUnary (UnaryFn.length pairSnd_mem_FP))

/-- A geometry-bounded projection from the internal shape can be computed in unary. -/
theorem expandedField_unary (limit : ℕ) (field : RealQEShape → ℕ)
    (reads : DirectoryNat (fun word => field (qeDecodedShape limit word)))
    (geometry : ∀ shape, field shape ≤ shape.geometrySize)
    (zero : field ⟨[], 0, 0, 0, 0⟩ = 0) :
    UnaryFn fun packet => field (qeExpandedShape limit packet) := by
  have count := reads.comp pairFst_mem_FP
  have short := UnaryFn.fromBitsLE_min count (UnaryFn.length pairSnd_mem_FP)
  apply (UnaryFn.ite (qeExpandedShapeFits_fpPred limit) short (UnaryFn.const 0)).of_eq
  intro packet
  by_cases h : qeExpandedShapeFits limit packet
  · simp only [h, ite_true, qeExpandedShape, Nat.fromBitsLE_bits]
    rw [min_eq_left ((geometry _).trans h)]
  · simp only [h, ite_false, qeExpandedShape, zero]

/-- The sum of all quantified dimensions is available in unary. -/
theorem qeExpandedVariables_unary (limit : ℕ) :
    UnaryFn (fun packet => quantifiedVariableCount (qeExpandedShape limit packet).blocks) :=
  expandedField_unary limit (fun shape => quantifiedVariableCount shape.blocks)
    (qeDecodedVolumes_directory limit)
    (fun shape => by unfold RealQEShape.geometrySize; omega) rfl

/-- The expanded header gives a polynomial-time unary atom count. -/
theorem qeExpandedAtoms_unary (limit : ℕ) :
    UnaryFn (fun packet => (qeExpandedShape limit packet).atomCount) :=
  expandedField_unary limit RealQEShape.atomCount (qeDecodedAtoms_directory limit)
    (fun shape => by unfold RealQEShape.geometrySize; omega) rfl

/-- The expanded header gives a polynomial-time unary degree bound. -/
theorem qeExpandedDegree_unary (limit : ℕ) :
    UnaryFn (fun packet => (qeExpandedShape limit packet).degreeBound) :=
  expandedField_unary limit RealQEShape.degreeBound (qeDecodedDegree_directory limit)
    (fun shape => by unfold RealQEShape.geometrySize; omega) rfl

/-- The expanded header gives a polynomial-time unary formula size. -/
theorem qeExpandedSyntax_unary (limit : ℕ) :
    UnaryFn (fun packet => (qeExpandedShape limit packet).formulaSize) :=
  expandedField_unary limit RealQEShape.formulaSize (qeDecodedSyntax_directory limit)
    (fun shape => by unfold RealQEShape.geometrySize; omega) rfl

/-- The magnitude width stays binary, including when its numerical value is large. -/
theorem qeExpandedWidth_directory (limit : ℕ) :
    DirectoryNat (fun packet => (qeExpandedShape limit packet).coefficientWidth) := by
  apply (DirectoryNat.branch (qeExpandedShapeFits_fpPred limit)
    ((qeDecodedWidth_directory limit).comp pairFst_mem_FP) (DirectoryNat.constant 0)).congr
  intro packet
  by_cases fits : qeExpandedShapeFits limit packet <;> simp [qeExpandedShape, fits]

end PolynomialSystems
