import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.BooleanStack
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.BooleanStackMetadata
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.Profile
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedDirectoryFields

/-! # Base truth circuit for unquantified Boolean matrices -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Read the original signs and normalized Boolean metadata in the recursive packet format. -/
abbrev qeBooleanStackBaseSchedule (shape : RealQEShape) : LayerSchedule :=
  let m := shape.atomCount
  let start := 1 + 2 * m
  qeBooleanStackSchedule (bitSource (start + renegarImportRetained shape)) m shape.formulaSize
    (shape.formulaSize.log2 + 1) (m.log2 + 1) start 1

/-- The base predicate reads a sign profile followed by the retained formula metadata. -/
theorem qeBooleanStackBase_literalCount (shape : RealQEShape) :
    (qeBooleanStackBaseSchedule shape).literalCount = 1 + 2 * shape.atomCount +
      renegarImportRetained shape := rfl

/-- The base predicate returns one truth bit. -/
theorem qeBooleanStackBase_resultCount (shape : RealQEShape) :
    (qeBooleanStackBaseSchedule shape).resultCount = 1 := rfl

/-- The base predicate circuit evaluates the original Boolean formula on the given sign row. -/
theorem qeBooleanStackBase_eval (input : RealQEFormula) (degree width : ℕ)
    (row : Fin input.atomCount → SignType) :
    (qeBooleanStackBaseSchedule (input.shape degree width)).circuit.eval
      (fun i => qeTruthInputBit row (renegarRetainedBits input degree width) i.val) 0 =
        input.formula.eval (fun i => sampleAtomSignValue (input.sign i) (row i)) := by
  let shape := input.shape degree width
  let start := 1 + 2 * input.atomCount
  let S := bitSource (start + renegarImportRetained shape)
  let metadata := renegarRetainedBits input degree width
  let packed := fun i : Fin S.literalCount => qeTruthInputBit row metadata i.val
  have hMeta (k : Fin (renegarImportRetained shape)) :
      S.contents packed S.depth (start + k.val) = metadata k := by
    let i : Fin S.literalCount := ⟨start + k.val, Nat.add_lt_add_left k.isLt _⟩
    exact (bitSource_contents packed i).trans (qeTruthInputBit_metadata row metadata k)
  have hSign (i : Fin input.atomCount) (b : Fin 2) :
      S.contents packed S.depth (qeBooleanStackSignAddress 1 i.val b.val) = recoverySignCode
        (row i) b := by
    have hInside : 1 + (2 * i.val + b.val) < start := by
      have hi := i.isLt
      have hb := b.isLt
      dsimp only [start]
      omega
    let k : Fin start := ⟨1 + (2 * i.val + b.val), hInside⟩
    let j : Fin S.literalCount := k.castLE (Nat.le_add_right _ _)
    have hTag : qeRetainedRowBits row k = decide (row i = if b.val = 0 then .pos else .zero) :=
      qeRetainedRowBits_tag row i b
    rw [qeBooleanStackSignAddress, Nat.mul_comm i.val 2]
    refine (bitSource_contents packed j).trans ((qeTruthInputBit_sign row metadata k).trans ?_)
    refine hTag.trans ?_
    by_cases hb : b.val = 0 <;> simp [recoverySignCode, hb]
  exact qeBooleanStackSchedule_eval (source := S) (q := input.formula.size.log2 + 1) packed
    input row
    (qeBooleanStackReads_of_metadata input row _ start 1 degree width hMeta hSign)
    (by
      simpa only [Nat.log2_eq_log_two] using
        (Nat.lt_pow_succ_log_self (by decide : 1 < 2) input.formula.size).le)

/-- The final base predicate register gives the Boolean formula value on the given signs. -/
theorem qeBooleanStackBase_contents (input : RealQEFormula) (degree width : ℕ)
    (row : Fin input.atomCount → SignType) :
    let T := qeBooleanStackBaseSchedule (input.shape degree width)
    T.contents (fun i => qeTruthInputBit row (renegarRetainedBits input degree width) i.val)
      T.depth 0 =
      input.formula.eval (fun i => sampleAtomSignValue (input.sign i) (row i)) := by
  intro T
  let packed := fun i : Fin T.literalCount => qeTruthInputBit row (renegarRetainedBits input
    degree width) i.val
  exact (T.eval_eq_contents packed (0 : Fin 1)).symm.trans (qeBooleanStackBase_eval input
    degree width row)

/-- The exact circuit initializes the sign-truth induction at the original state. -/
theorem qeBooleanStackBase_signTruth (input : RealQEFormula) (degree width : ℕ) :
    let T := qeBooleanStackBaseSchedule (input.shape degree width)
    (BlockState.ofFormula input).SignTruth (fun row =>
      T.contents (fun i => qeTruthInputBit row (renegarRetainedBits input degree width) i.val)
        T.depth 0) := by
  intro T x
  have h := qeBooleanStackBase_contents input degree width ((BlockState.ofFormula
    input).signVector x)
  exact (iff_of_eq (congrArg (fun b => b = true) h)).trans (BlockState.ofInput_signTruth input x)

private theorem qeBooleanStackBase_power_unary {f : List Bool → ℕ} (h : DirectoryNat f) :
    UnaryFn (fun x => (f x).log2 + 1) :=
  ((UnaryFn.const 1).max h.size_unary).of_eq (fun x => (qeBinaryWidth_eq (f x)).symm)

/-- The base truth circuit has a compact directory on the expanded shape tape. -/
theorem qeBooleanStackBase_directory (limit : ℕ) :
    LayerDirectory (fun x => qeBooleanStackBaseSchedule (qeExpandedShape limit x)) := by
  let atoms := DirectoryNat.ofUnary (qeExpandedAtoms_unary limit)
  let nodes := DirectoryNat.ofUnary (qeExpandedSyntax_unary limit)
  let start := (DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul atoms)
  let kept := (atoms.mul (.constant 3)).add (qeExpandedSyntaxLength_directory limit)
  exact qeBooleanStackSchedule_directory (LayerDirectory.source (start.add kept)) atoms nodes
    (qeBooleanStackBase_power_unary nodes) (qeBooleanStackBase_power_unary atoms) start
      (.constant 1)

/-- Compute the base predicate clock in unary from the expanded shape. -/
theorem qeBooleanStackBase_unaryDepth (limit : ℕ) :
    UnaryFn (fun x => (qeBooleanStackBaseSchedule (qeExpandedShape limit x)).depth) := by
  let source x := bitSource (1 + 2 * (qeExpandedShape limit x).atomCount +
    renegarImportRetained (qeExpandedShape limit x))
  exact qeBooleanStackSchedule_unaryDepth (source := source) (.const 0) (qeExpandedSyntax_unary
    limit)
    (qeBooleanStackBase_power_unary (DirectoryNat.ofUnary (qeExpandedAtoms_unary limit)))

end RelativizedClasses
