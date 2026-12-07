import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.InitLayout
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ExpandedDirectoryFields
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.RebaseDirectory

/-! # The compact directory for the normalized initial Renegar bank -/

namespace RelativizedClasses

open PolynomialSystems Complexity

/-- The normalized route computes one target address and one old source address
using compact binary arithmetic. -/
theorem renegarInitSchedule_directory (limit : ℕ) {q w radix : List Bool → ℕ}
    (hq : UnaryFn q) (hw : UnaryFn w) (hradix : DirectoryNat radix) :
    LayerDirectory (fun packet => renegarInitSchedule (qeExpandedShape limit packet)
      (q packet) (w packet) (radix packet)) := by
  let A := DirectoryNat.ofUnary (qeExpandedAtoms_unary limit)
  let d := DirectoryNat.ofUnary (qeExpandedDegree_unary limit)
  let n := (qeExpandedVariables_unary limit).add (UnaryFn.const 1)
  let slots := DirectoryNat.twoPow hq
  let bits := DirectoryNat.twoPow hw
  let words := slots.mul bits
  let normalized := A.mul words
  let oldCount := qeExpandedCoefficientCount_directory limit
  let original := (A.mul oldCount).mul bits
  let retained := (A.mul (DirectoryNat.constant 3)).add (qeExpandedSyntaxLength_directory limit)
  apply (renegarExpandedImportDirectory limit hw).routeInto
    (LayerDirectory.source (normalized.add retained))
  intro packet layer wire hp _ hi
  let atomWidth := words.comp hp
  let wordWidth := bits.comp hp
  let originalSlots := oldCount.comp hp
  let offset := hi.mod atomWidth
  let atom := hi.div atomWidth
  let slot := offset.div wordWidth
  let bit := offset.mod wordWidth
  let degree := d.comp hp
  let dimension := n.comp hp
  let B := hradix.comp hp
  let old := (DirectoryNat.rebaseExponentAddress dimension B
    (degree.add (DirectoryNat.constant 1)) slot).congr (fun _ => rebaseExponentAddress_eq _ _ _ _)
  let source := (((atom.mul originalSlots).add old).mul wordWidth).add bit
  let active := (slot.lt (B.powUnary dimension)).and
    ((DirectoryNat.exponentDegree dimension B slot).le degree)
  let copyMeta := (original.comp hp).add (hi.sub (normalized.comp hp))
  exact .branch (hi.lt (normalized.comp hp))
    (.branch active (.copy source) (DirectoryGate.constant false)) (.copy copyMeta)

end RelativizedClasses
