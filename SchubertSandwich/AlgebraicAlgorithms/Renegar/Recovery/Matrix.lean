import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.EntryRead
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.DeterminantCircuit

/-! # The child character matrix from its retained pattern and exponent bank -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The character circuit reads two live row tags and then the selected coordinate flags. -/
structure RecoveryMatrixFields where
  /-- The address of a sign pattern's activity bit. -/
  patternActive : ℕ → ℕ
  /-- The address of a query's activity bit. -/
  queryActive : ℕ → ℕ
  /-- The address of an encoded sign bit at a pattern and coordinate. -/
  signBit : ℕ → ℕ → ℕ → ℕ
  /-- The address of an encoded exponent bit at a query and coordinate. -/
  powerBit : ℕ → ℕ → ℕ → ℕ

/-- Polynomial-time read addresses for pattern and query activity and the sign and exponent bits of
a recovery matrix. -/
structure RecoveryMatrixFieldDirectory (E : List Bool → RecoveryMatrixFields) : Prop where
  patternActive : ∀ {shape : List Bool → List Bool} {r : List Bool → ℕ},
    shape ∈ FP → DirectoryNat r → DirectoryNat (fun x => (E (shape x)).patternActive (r x))
  queryActive : ∀ {shape : List Bool → List Bool} {r : List Bool → ℕ},
    shape ∈ FP → DirectoryNat r → DirectoryNat (fun x => (E (shape x)).queryActive (r x))
  signBit : ∀ {shape : List Bool → List Bool} {r j b : List Bool → ℕ},
    shape ∈ FP → DirectoryNat r → DirectoryNat j → DirectoryNat b →
      DirectoryNat (fun x => (E (shape x)).signBit (r x) (j x) (b x))
  powerBit : ∀ {shape : List Bool → List Bool} {r j b : List Bool → ℕ},
    shape ∈ FP → DirectoryNat r → DirectoryNat j → DirectoryNat b →
      DirectoryNat (fun x => (E (shape x)).powerBit (r x) (j x) (b x))

/-- Route one padded matrix cell's sign, exponent and activity inputs to its character-entry
circuit. -/
def recoveryMatrixArgument (q k capacity : ℕ) (E : RecoveryMatrixFields) (wire : ℕ)
    : AddressedGate :=
  let C := recoveryEntrySchedule k
  let r := wire / C.width / 2 ^ q
  let c := wire / C.width % 2 ^ q
  let b := wire % C.width
  let w := (recoveryCharacterSchedule k).literalCount
  if b < w then
    if b % 4 < 2 then
      if c < capacity then .copy (E.signBit c (b / 4) (b % 4)) else .constant false
    else if r < capacity then .copy (E.powerBit r (b / 4) (b % 4 - 2)) else .constant false
  else if b = w then
    if c < capacity then .copy (E.patternActive c) else .constant false
  else if b = w + 1 then
    if r < capacity then .copy (E.queryActive r) else .constant false
  else if b = w + 2 then .constant (decide (r = c)) else .constant false

/-- Evaluate all recovery matrix cells in parallel and carry the original source registers. -/
abbrev recoveryMatrixGrid (S : LayerSchedule) (q k capacity : ℕ) (E : RecoveryMatrixFields)
    : LayerSchedule :=
  let C := recoveryEntrySchedule k
  let W := C.replicate (2 ^ q * 2 ^ q)
  S.routeInto (W.carryAlong S.width) (W.carryRoute (recoveryMatrixArgument q k capacity E)
    AddressedGate.copy)

/-- Expand a two-bit signed matrix entry into its modular word representation. -/
def recoveryMatrixWordRoute (q k wire : ℕ) : AddressedGate :=
  let C := recoveryEntrySchedule k
  let cell := wire / 2 ^ q
  let place := cell * C.width
  if wire % 2 ^ q = 0 then .copy place else .conj place (place + 2)

/-- For high bits, retain the presence flag and complement the positivity flag in spare wire 2. -/
def recoveryMatrixNegateRoute (k : ℕ) (gridWidth wire : ℕ) : AddressedGate :=
  let C := recoveryEntrySchedule k
  if wire < gridWidth ∧ wire % C.width = 2 then .neg (wire - 1) else .copy wire

/-- Prepare the computed matrix signs for modular word encoding while retaining the source. -/
abbrev recoveryMatrixSignGrid (S : LayerSchedule) (q k capacity : ℕ) (E : RecoveryMatrixFields)
    : LayerSchedule :=
  let G := recoveryMatrixGrid S q k capacity E
  let gridWidth := (2 ^ q * 2 ^ q) * (recoveryEntrySchedule k).width
  G.routeInto (bitSource (gridWidth + S.width)) (recoveryMatrixNegateRoute k gridWidth)

/-- Gather the encoded matrix entries and copy the retained source frame behind them. -/
def recoveryMatrixCollect (q k wire : ℕ) : AddressedGate :=
  let gridWidth := (2 ^ q * 2 ^ q) * (recoveryEntrySchedule k).width
  if wire < matrixBitWidth q then recoveryMatrixWordRoute q k wire
  else .copy (gridWidth + (wire - matrixBitWidth q))

/-- The first bank is the padded character matrix, then the original register frame. -/
abbrev recoveryMatrixFrame (S : LayerSchedule) (q k capacity : ℕ) (E : RecoveryMatrixFields)
    : LayerSchedule :=
  (recoveryMatrixSignGrid S q k capacity E).routeInto (bitSource (matrixBitWidth q + S.width))
    (recoveryMatrixCollect q k)

/-- The parallel character-matrix grid has a polynomial-time directory from its compact field
addresses. -/
theorem recoveryMatrixGridDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q k capacity : List Bool → ℕ} (hq : UnaryFn q) (hk : UnaryFn k) (hCap : DirectoryNat capacity)
    {E : List Bool → RecoveryMatrixFields} (hE : RecoveryMatrixFieldDirectory E) :
    LayerDirectory (fun x => recoveryMatrixGrid (S x) (q x) (k x) (capacity x) (E x)) := by
  let C := recoveryEntryScheduleDirectory hk
  let N := DirectoryNat.twoPow hq
  let W := C.replicate (N.mul N)
  apply hS.routeCarryAlong W hS.width
  · intro shape layer wire hs _ hw
    let c := DirectoryNat.constant
    let n := N.comp hs
    let cap := hCap.comp hs
    let dim := C.width.comp hs
    let row := (hw.div dim).div n
    let col := (hw.div dim).mod n
    let b := hw.mod dim
    let w := (recoveryCharacterScheduleDirectory hk).literalCount.comp hs
    let coord := b.div (c 4)
    let tag := b.mod (c 4)
    let no := DirectoryGate.constant false
    exact .branch (b.lt w)
      (.branch (tag.lt (c 2))
        (.branch (col.lt cap) (.copy (hE.signBit hs col coord tag)) no)
        (.branch (row.lt cap) (.copy (hE.powerBit hs row coord (tag.sub (c 2)))) no))
      (.branch (b.eq w) (.branch (col.lt cap) (.copy (hE.patternActive hs col)) no)
        (.branch (b.eq (w.add (c 1))) (.branch (row.lt cap) (.copy (hE.queryActive hs row)) no)
          (.branch (b.eq (w.add (c 2))) (.test (row.eq col)) no)))
  · exact fun _ _ hw => .copy hw

/-- The complete packed recovery matrix with its retained source frame has a polynomial-time
directory. -/
theorem recoveryMatrixFrameDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q k capacity : List Bool → ℕ} (hq : UnaryFn q) (hk : UnaryFn k) (hCap : DirectoryNat capacity)
    {E : List Bool → RecoveryMatrixFields} (hE : RecoveryMatrixFieldDirectory E) :
    LayerDirectory (fun x => recoveryMatrixFrame (S x) (q x) (k x) (capacity x) (E x)) := by
  let C := recoveryEntryScheduleDirectory hk
  let G := recoveryMatrixGridDirectory hS hq hk hCap hE
  let N := DirectoryNat.twoPow hq
  let cells := N.mul N
  let gridWidth := cells.mul C.width
  let matrix := cells.mul N
  let W := gridWidth.add hS.width
  have H : LayerDirectory (fun x => recoveryMatrixSignGrid (S x) (q x) (k x) (capacity x)
    (E x)) := by
    apply G.routeInto (LayerDirectory.source W)
    intro shape layer wire hs _ hw
    exact .branch ((hw.lt (gridWidth.comp hs)).and ((hw.mod (C.width.comp hs)).eq (.constant 2)))
      (.neg (hw.sub (.constant 1))) (.copy hw)
  apply H.routeInto (LayerDirectory.source (matrix.add hS.width))
  intro shape layer wire hs _ hw
  let n := N.comp hs
  let base := (hw.div n).mul (C.width.comp hs)
  exact .branch (hw.lt (matrix.comp hs))
    (.branch ((hw.mod n).eq (.constant 0)) (.copy base) (.conj base (base.add (.constant 2))))
    (.copy ((gridWidth.comp hs).add (hw.sub (matrix.comp hs))))

end RelativizedClasses
