import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.MatrixProduct
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory

/-! # Physical routing for a fixed-capacity tensor query matrix -/

namespace RelativizedClasses

open Complexity

/-- Store the two child matrices as consecutive packed square arrays of words. -/
abbrev signTensorWordSource (q : ℕ) : LayerSchedule := bitSource (2 * matrixBitWidth q)

/-- Index a bit of a matrix word by row, then column, then bit within the word. -/
def tensorWordAddress (q row col bit : ℕ) : ℕ :=
  (row * 2 ^ q + col) * 2 ^ q + bit

/-- Feed each independent product the two child entries belonging to its pair cell. -/
def signTensorWordRoute (q right wire : ℕ) : AddressedGate :=
  let s := 2 ^ q
  let w := (productSchedule q).width
  let cell := wire / w
  let row := cell / s
  let col := cell % s
  let bit := wire % w
  if bit < s then .copy (tensorWordAddress q (row / right) (col / right) bit)
  else if bit < 2 * s then
    .copy (matrixBitWidth q + tensorWordAddress q (row % right) (col % right) (bit - s))
  else .constant false

/-- Compute all tensor entries in parallel from the corresponding pairs of child entries. -/
abbrev signTensorWordBank (q right : ℕ) : LayerSchedule :=
  (signTensorWordSource q).routeInto ((productSchedule q).replicate (2 ^ q * 2 ^ q))
    (signTensorWordRoute q right)

/-- Outside the configured square, put ones on the diagonal and zeros elsewhere. -/
def signTensorWordCollect (q capacity wire : ℕ) : AddressedGate :=
  let s := 2 ^ q
  let cell := wire / s
  let row := cell / s
  let col := cell % s
  let bit := wire % s
  if row < capacity ∧ col < capacity then .copy (cell * (productSchedule q).width + bit)
  else .constant (decide (row = col ∧ bit = 0))

/-- Collect the tensor entries into the configured square and fill its complement with identity
padding. -/
abbrev signTensorWordMatrix (q left right : ℕ) : LayerSchedule :=
  (signTensorWordBank q right).routeInto (bitSource (matrixBitWidth q))
    (signTensorWordCollect q (left * right))

/-- Compute the directory for the child-entry products and the identity-padded collection. -/
theorem signTensorWordMatrixDirectory {q left right : List Bool → ℕ} (hq : UnaryFn q)
    (hl : DirectoryNat left) (hr : DirectoryNat right) :
    LayerDirectory (fun x => signTensorWordMatrix (q x) (left x) (right x)) := by
  let N := DirectoryNat.twoPow hq
  let n₂ := N.mul N
  let W := n₂.mul N
  let P := productDirectory hq
  have hBank : LayerDirectory (fun x => signTensorWordBank (q x) (right x)) := by
    apply (LayerDirectory.source ((DirectoryNat.constant 2).mul W)).routeInto (P.replicate n₂)
    intro shape layer wire hs _ hw
    let n := N.comp hs
    let w := P.width.comp hs
    let d := hr.comp hs
    let cell := hw.div w
    let row := cell.div n
    let col := cell.mod n
    let bit := hw.mod w
    let addr {i j b : List Bool → ℕ} (hi : DirectoryNat i) (hj : DirectoryNat j)
        (hb : DirectoryNat b) :
        DirectoryNat (fun x => tensorWordAddress (q (shape x)) (i x) (j x) (b x)) :=
      (((hi.mul n).add hj).mul n).add hb
    exact .branch (bit.lt n) (.copy (addr (row.div d) (col.div d) bit))
      (.branch (bit.lt ((DirectoryNat.constant 2).mul n))
        (.copy ((W.comp hs).add (addr (row.mod d) (col.mod d) (bit.sub n))))
        (DirectoryGate.constant false))
  apply hBank.routeInto (LayerDirectory.source W)
  intro shape layer wire hs _ hw
  let n := N.comp hs
  let cell := hw.div n
  let row := cell.div n
  let col := cell.mod n
  let bit := hw.mod n
  let cap := (hl.mul hr).comp hs
  exact .branch ((row.lt cap).and (col.lt cap)) (.copy ((cell.mul (P.width.comp hs)).add bit))
    (.test ((row.eq col).and (bit.eq (DirectoryNat.constant 0))))

end RelativizedClasses
