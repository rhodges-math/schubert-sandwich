import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.ShapeBinaryFields
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatDivision

/-! # Decode all fields of a shape with a fixed bound on quantifier blocks -/

namespace PolynomialSystems

open Complexity RelativizedClasses

local notation "fieldOf" => PolynomialSystems.naturalField
local notation "polarityOf" => PolynomialSystems.polarityBit

/-- Read at most the requested number of blocks and the fixed cap. -/
def qeReadBlocks : ℕ → ℕ → List Bool → List (RealQuantifier × ℕ)
  | 0, _, _ => []
  | limit + 1, request, word =>
    if request = 0 then []
    else qeBlock word :: qeReadBlocks limit (request - 1) (qeBlockTail word)

private def qeSkipBlocks : ℕ → ℕ → List Bool → List Bool
  | 0, _, word => word
  | limit + 1, request, word =>
    if request = 0 then word
    else qeSkipBlocks limit (request - 1) (qeBlockTail word)

private theorem qeSkipBlocks_mem_FP (limit : ℕ) {n : List Bool → ℕ}
    {word : List Bool → List Bool} (hn : DirectoryNat n) (hw : word ∈ FP) :
    (fun x => qeSkipBlocks limit (n x) (word x)) ∈ FP := by
  induction limit generalizing n word with
  | zero => exact hw
  | succ limit ih =>
    have next := ih (hn.sub (DirectoryNat.constant 1)) (mem_FP_comp hw qeBlockTail_mem_FP)
    exact FPPred.ite_mem_FP (hn.eq (DirectoryNat.constant 0)) hw next

private theorem qeReadBlocks_count_directory (limit : ℕ) {n : List Bool → ℕ}
    {word : List Bool → List Bool} (hn : DirectoryNat n) (hw : word ∈ FP) :
    DirectoryNat (fun x => quantifiedVariableCount (qeReadBlocks limit (n x) (word x))) := by
  induction limit generalizing n word with
  | zero => exact DirectoryNat.constant 0
  | succ limit ih =>
    have width := DirectoryNat.read (mem_FP_comp hw qeBlockWidth_mem_FP)
    have next := ih (hn.sub (DirectoryNat.constant 1)) (mem_FP_comp hw qeBlockTail_mem_FP)
    apply (DirectoryNat.branch (hn.eq (DirectoryNat.constant 0)) (DirectoryNat.constant 0)
      (width.add next)).congr
    intro x
    by_cases e : n x = 0
    · simp only [e, ite_true, qeReadBlocks, quantifiedVariableCount]
    · simp only [e, ite_false, qeReadBlocks, quantifiedVariableCount, qeBlock, Function.comp_apply]

/-- Nonnumeric quantifier tags are read only for the declared prefix length. -/
def qeDecodedBlockCount (word : List Bool) : ℕ := Nat.fromBitsLE (qeFieldBits word)

/-- Drop the block count and all present quantifier blocks up to the fixed limit. -/
def qeDecodedTrailer (limit : ℕ) (word : List Bool) : List Bool :=
  qeSkipBlocks limit (qeDecodedBlockCount word) (qeFieldTail word)

/-- Decode a binary shape with at most the fixed number of prefix blocks. -/
def qeDecodedShape (limit : ℕ) (word : List Bool) : RealQEShape :=
  let trailer := qeDecodedTrailer limit word
  let degree := qeFieldTail trailer
  let width := qeFieldTail degree
  ⟨qeReadBlocks limit (qeDecodedBlockCount word) (qeFieldTail word),
    Nat.fromBitsLE (qeFieldBits trailer), Nat.fromBitsLE (qeFieldBits degree),
    Nat.fromBitsLE (qeFieldBits width), Nat.fromBitsLE (qeFieldBits (qeFieldTail width))⟩

/-- Parsing the shape's compact atom, degree, width and syntax fields is polynomial time. -/
theorem qeDecodedTrailer_mem_FP (limit : ℕ) : qeDecodedTrailer limit ∈ FP :=
  qeSkipBlocks_mem_FP limit (DirectoryNat.read qeFieldBits_mem_FP) qeFieldTail_mem_FP

/-- The binary directory computes the total number of quantified variables in a decoded shape. -/
theorem qeDecodedVolumes_directory (limit : ℕ) :
    DirectoryNat (fun word => quantifiedVariableCount (qeDecodedShape limit word).blocks) :=
  qeReadBlocks_count_directory limit (DirectoryNat.read qeFieldBits_mem_FP) qeFieldTail_mem_FP

/-- The binary directory computes the atom count from a decoded shape. -/
theorem qeDecodedAtoms_directory (limit : ℕ) :
    DirectoryNat (fun word => (qeDecodedShape limit word).atomCount) :=
  DirectoryNat.read (mem_FP_comp (qeDecodedTrailer_mem_FP limit) qeFieldBits_mem_FP)

/-- The binary directory reads the input degree bound from a decoded shape. -/
theorem qeDecodedDegree_directory (limit : ℕ) :
    DirectoryNat (fun word => (qeDecodedShape limit word).degreeBound) :=
  DirectoryNat.read (mem_FP_comp (mem_FP_comp (qeDecodedTrailer_mem_FP limit) qeFieldTail_mem_FP)
    qeFieldBits_mem_FP)

/-- The binary directory reads the coefficient width from a decoded shape. -/
theorem qeDecodedWidth_directory (limit : ℕ) :
    DirectoryNat (fun word => (qeDecodedShape limit word).coefficientWidth) :=
  DirectoryNat.read (mem_FP_comp
    (mem_FP_comp (mem_FP_comp (qeDecodedTrailer_mem_FP limit) qeFieldTail_mem_FP)
      qeFieldTail_mem_FP)
    qeFieldBits_mem_FP)

/-- The binary directory reads the formula size from a decoded shape. -/
theorem qeDecodedSyntax_directory (limit : ℕ) :
    DirectoryNat (fun word => (qeDecodedShape limit word).formulaSize) :=
  DirectoryNat.read (mem_FP_comp (mem_FP_comp
    (mem_FP_comp (mem_FP_comp (qeDecodedTrailer_mem_FP limit) qeFieldTail_mem_FP)
      qeFieldTail_mem_FP)
    qeFieldTail_mem_FP) qeFieldBits_mem_FP)

/-- The numerical geometry can already be calculated as a compact binary word. -/
theorem qeDecodedGeometry_directory (limit : ℕ) :
    DirectoryNat (fun word => (qeDecodedShape limit word).geometrySize) :=
  ((((qeDecodedVolumes_directory limit).add (qeDecodedAtoms_directory limit)).add
    (qeDecodedSyntax_directory limit)).add (qeDecodedDegree_directory limit)).add
    (DirectoryNat.constant 1)

private def qeEncodedBlocks (blocks : List (RealQuantifier × ℕ)) : List Bool :=
  blocks.flatMap (fun (q, width) => polarityOf q :: fieldOf width)

private theorem qeDecodedBlocks_code (blocks : List (RealQuantifier × ℕ)) (limit : ℕ)
    (within : blocks.length ≤ limit) (tail : List Bool) :
    qeReadBlocks limit blocks.length (qeEncodedBlocks blocks ++ tail) = blocks ∧
      qeSkipBlocks limit blocks.length (qeEncodedBlocks blocks ++ tail) = tail := by
  induction blocks generalizing limit with
  | nil => cases limit <;> exact ⟨rfl, rfl⟩
  | cons first rest ih =>
    obtain ⟨q, width⟩ := first
    cases limit with
    | zero => simp at within
    | succ limit =>
      have left := ih limit (Nat.le_of_succ_le_succ within)
      have next : qeEncodedBlocks ((q, width) :: rest) ++ tail =
          polarityOf q :: (fieldOf width ++ (qeEncodedBlocks rest ++ tail)) := by
        simp only [qeEncodedBlocks, List.flatMap_cons, List.cons_append, List.append_assoc]
      simp only [next, List.length_cons, qeReadBlocks, qeSkipBlocks, Nat.succ_ne_zero, ite_false,
        Nat.add_sub_cancel, qeBlock_code, qeBlockTail_code, left.1, left.2, and_self]

/-- On a canonical header within the block cap, both quantifiers and numeric fields are exact. -/
theorem qeDecodedShape_wire (shape : RealQEShape) (limit : ℕ)
    (within : shape.blocks.length ≤ limit) : qeDecodedShape limit shape.wire = shape := by
  let tail := fieldOf shape.atomCount ++ fieldOf shape.degreeBound ++
    fieldOf shape.coefficientWidth ++ fieldOf shape.formulaSize
  have encoded : shape.wire = fieldOf shape.blocks.length ++ (qeEncodedBlocks shape.blocks
    ++ tail) := by
    simp only [RealQEShape.wire, qeEncodedBlocks, tail, List.append_assoc]
  have fields := qeDecodedBlocks_code shape.blocks limit within tail
  unfold qeDecodedShape qeDecodedTrailer qeDecodedBlockCount
  rw [encoded, qeFieldValue_code, qeFieldTail_code, fields.1, fields.2]
  dsimp only [tail]
  have last : Nat.fromBitsLE (qeFieldBits (fieldOf shape.formulaSize)) = shape.formulaSize := by
    simpa only [List.append_nil] using qeFieldValue_code shape.formulaSize []
  simp only [List.append_assoc, qeFieldTail_code, qeFieldValue_code, last]
end PolynomialSystems
