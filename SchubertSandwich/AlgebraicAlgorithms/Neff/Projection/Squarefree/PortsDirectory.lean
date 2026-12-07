import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Ports
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Resources

/-! # Compact addresses and clocks for one coordinate normalization -/

namespace RelativizedClasses

open Complexity Polynomial
open scoped Polynomial

/-- The source consists of one coefficient-major integer polynomial. -/
theorem neffProjectionNormalize_literalCount (q size degree width : ℕ) :
    (neffProjectionNormalizeSchedule q size degree width).literalCount = 2 ^ q * 2 ^ q := rfl

/-- All coordinate normalization instructions have compact directory entries. -/
theorem neffProjectionNormalizeDirectory {q size degree width : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (hd : DirectoryNat degree) (hw : DirectoryNat width) :
    LayerDirectory (fun x => neffProjectionNormalizeSchedule (q x) (size x) (degree x)
      (width x)) := by
  unfold neffProjectionNormalizeSchedule
  let n := DirectoryNat.twoPow hq
  let W := n.mul n
  let A := LayerDirectory.source W
  let B := integerMultiplicityLayerDirectory hq hs hd (DirectoryNat.constant 1) hw
  let F := A.parallelPair B
  let N := signedNegationDirectory hq
  apply F.routeInto (projectionSignCorrectionDirectory hq)
  intro shape layer wire hf hl hi
  let n' := n.comp hf
  let W' := W.comp hf
  let stride := N.width.comp hf
  let r := hi.div stride
  let bit := hi.mod stride
  exact .branch (bit.lt n') (.branch (r.lt n') (.copy (W'.add ((r.mul n').add bit)))
      (.copy (((hd.comp hf).mul n').add bit))) (DirectoryGate.constant false)

/-- A coordinate normalizer has unary depth on the compact shape request. -/
theorem neffProjectionNormalizeDepth_unary {q size degree width : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (hd : DirectoryNat degree) :
    UnaryFn (fun x => (neffProjectionNormalizeSchedule (q x) (size x) (degree x) (width
      x)).depth) := by
  let A := fun x => bitSource (2 ^ q x * 2 ^ q x)
  let B := fun x => integerMultiplicityLayerSchedule (q x) (size x) (degree x) 1 (width x)
  have hB : UnaryFn (fun x => (B x).depth) :=
    integerMultiplicityLayerDepth_unary hq hs (integerMultiplicityLogDepth_unary hd)
  have F := parallelPairDepth_unary (A := A) (B := B) (.const 0) hB
  unfold neffProjectionNormalizeSchedule
  exact F.add ((UnaryFn.const 1).add (projectionSignCorrectionDepth_unary hq))

/-- The common capacity also bounds the source degree and its signed leading word. -/
theorem neffProjectionNormalizeInput_fits {q size degree bits : ℕ} {p : ℤ[X]}
    (hcap : integerMultiplicityCapacity size degree bits < 2 ^ q)
    (hc : ∀ i, |p.coeff i| ≤ (2 : ℤ) ^ bits) :
    degree < 2 ^ q ∧ signedWordFits (2 ^ q) p.leadingCoeff := by
  unfold integerMultiplicityCapacity at hcap
  dsimp only at hcap
  exact ⟨by omega, signedWordFits_of_abs_le (show bits+1 < 2^q by omega) (p.coeff_natDegree ▸
    hc p.natDegree)⟩

end RelativizedClasses
