import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.DensePolynomialLinearOps
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.Grid

/-! # Pack a row-major Gram readout into characteristic pencil operands -/

namespace RelativizedClasses

open Complexity

/-- Read a block's literal at a typed coordinate, with zeros beyond its prefix. -/
theorem LayerSchedule.packBlocks_at (S : LayerSchedule) {blocks : ℕ}
    (inputs : Fin blocks → Fin S.literalCount → Bool) (block : Fin blocks) (bit : Fin S.width) :
    S.packBlocks inputs ⟨block.val * S.width + bit.val, block_address_lt block bit⟩ =
      if hit : bit.val < S.literalCount then inputs block ⟨bit.val, hit⟩ else false := by
  simp only [LayerSchedule.packBlocks, block_address_div block bit, block_address_mod block bit]

/-- Copy a shifted base coefficient or emit the diagonal indeterminate.
The source rows share a strided coefficient prefix, starting at the given offset. -/
def gramPencilOperandGate (q n base offset stride entry slot : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := N * N
  let valid := entry < n * n
  if slot < W then
    .constant (decide (valid ∧ entry / n = entry % n ∧ slot = N))
  else if slot < 2 * W ∧ valid then
    let shifted := slot - W
    let degree := shifted / N
    if degree % base = 0 then
      .copy (offset + (entry * stride + (degree / base * N + shifted % N)))
    else .constant false
  else .constant false

/-- Decode the destination's block and the local address of its operand. -/
def gramPencilOperandsRoute (q n base offset stride wire : ℕ) : AddressedGate :=
  let width := (densePolynomialLinearOp q true).width
  gramPencilOperandGate q n base offset stride (wire / width) (wire % width)

/-- At a typed block address the two index divisions recover the entry and slot. -/
theorem gramPencilOperandsRoute_block {q n base offset stride : ℕ}
    (entry : Fin (2 ^ q)) (slot : Fin (densePolynomialLinearOp q true).width) :
    gramPencilOperandsRoute q n base offset stride
      (entry.val * (densePolynomialLinearOp q true).width + slot.val) =
    gramPencilOperandGate q n base offset stride entry.val slot.val := by
  let W := (densePolynomialLinearOp q true).width
  change gramPencilOperandGate q n base offset stride
    ((entry.val * W + slot.val) / W) ((entry.val * W + slot.val) % W) = _
  rw [block_address_div entry slot, block_address_mod entry slot]

/-- Subtract the shifted matrix entries from the diagonal variable, simultaneously. -/
abbrev gramPencilBank (source : LayerSchedule) (q n base offset stride : ℕ) : LayerSchedule :=
  source.routeInto ((densePolynomialLinearOp q true).replicate (2 ^ q))
    (gramPencilOperandsRoute q n base offset stride)

/-- The subtraction bank's source address is given by compact binary division and remainder. -/
theorem gramPencilOperandsDirectory {q n base offset stride : List Bool → ℕ} (hq : UnaryFn q)
    (hn : DirectoryNat n) (hb : DirectoryNat base) (ho : DirectoryNat offset)
    (hs : DirectoryNat stride) :
    DirectoryRouter (fun shape _ wire =>
      gramPencilOperandsRoute (q shape) (n shape) (base shape) (offset shape) (stride shape)
        wire) := by
  intro shape layer wire hshape _ hw
  let N := (DirectoryNat.twoPow hq).comp hshape
  let W := N.mul N
  let width := ((densePolynomialLinearOpDirectory hq true).width).comp hshape
  let dim := hn.comp hshape
  let B := hb.comp hshape
  let entry := hw.div width
  let slot := hw.mod width
  let valid := entry.lt (dim.mul dim)
  let diagonal := valid.and (((entry.div dim).eq (entry.mod dim)).and (slot.eq N))
  let shifted := slot.sub W
  let degree := shifted.div N
  let addr := (ho.comp hshape).add
    ((entry.mul (hs.comp hshape)).add (((degree.div B).mul N).add (shifted.mod N)))
  exact .branch (slot.lt W) (.test diagonal)
    (.branch ((slot.lt ((DirectoryNat.constant 2).mul W)).and valid)
      (.branch ((degree.mod B).eq (.constant 0)) (.copy addr) (.constant false))
      (.constant false))

/-- The entire entry bank is an addressed schedule with polynomial-time directory. -/
theorem gramPencilBankDirectory {source : List Bool → LayerSchedule} (hS : LayerDirectory source)
    {q n base offset stride : List Bool → ℕ} (hq : UnaryFn q)
    (hn : DirectoryNat n) (hb : DirectoryNat base) (ho : DirectoryNat offset)
    (hs : DirectoryNat stride) :
    LayerDirectory (fun shape => gramPencilBank (source shape) (q shape) (n shape)
      (base shape) (offset shape) (stride shape)) :=
  hS.routeInto ((densePolynomialLinearOpDirectory hq true).replicate (DirectoryNat.twoPow hq))
    (gramPencilOperandsDirectory hq hn hb ho hs)

/-- The determinant grid takes padded squares. The unused diagonal gets coefficient one. -/
def gramPencilGridGate (q n cell bit : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let i := cell / N
  let j := cell % N
  if bit < N * N then
    if i < n ∧ j < n then
      .copy ((i * n + j) * (densePolynomialLinearOp q true).width + bit)
    else .constant (decide (i = j ∧ bit = 0))
  else .constant false

/-- Divide a determinant-grid literal address into its cell and local bit. -/
def gramPencilGridRoute (q n wire : ℕ) : AddressedGate :=
  let width := (integerPolynomialGrid q).width
  gramPencilGridGate q n (wire / width) (wire % width)

/-- The grid gate at a typed address reads the specified cell and bit. -/
theorem gramPencilGridRoute_block {q n : ℕ}
    (cell : Fin (2 ^ q * 2 ^ q)) (bit : Fin (integerPolynomialGrid q).width) :
    gramPencilGridRoute q n (cell.val * (integerPolynomialGrid q).width + bit.val) =
      gramPencilGridGate q n cell.val bit.val := by
  let W := (integerPolynomialGrid q).width
  change gramPencilGridGate q n ((cell.val * W + bit.val) / W) ((cell.val * W + bit.val) % W) = _
  rw [block_address_div cell bit, block_address_mod cell bit]

/-- The grid route reads the row and column from the padded cell index. -/
theorem gramPencilGridRouteDirectory {q n : List Bool → ℕ} (hq : UnaryFn q)
    (hn : DirectoryNat n) :
    DirectoryRouter (fun shape _ wire => gramPencilGridRoute (q shape) (n shape) wire) := by
  intro shape layer wire hshape _ hw
  let N := (DirectoryNat.twoPow hq).comp hshape
  let dim := hn.comp hshape
  let w := ((integerPolynomialGridDirectory hq).width).comp hshape
  let cell := hw.div w
  let bit := hw.mod w
  let i := cell.div N
  let j := cell.mod N
  let entry := (i.mul dim).add j
  let W := ((densePolynomialLinearOpDirectory hq true).width).comp hshape
  exact .branch (bit.lt (N.mul N))
    (.branch ((i.lt dim).and (j.lt dim)) (.copy ((entry.mul W).add bit))
      (.test ((i.eq j).and (bit.eq (.constant 0)))))
    (.constant false)

end RelativizedClasses
