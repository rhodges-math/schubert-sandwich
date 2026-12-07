import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.MatrixRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Construction.Prepared
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignTensor.WordMatrix

/-! # Prepare the padded tensor matrix and route the active local queries -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Locate the activity bit and sign or exponent coordinate bits in a packed child table. -/
def recoveryChildFields (L : SignMergePairLayout) (start : ℕ) : RecoveryMatrixFields where
  patternActive row := start + row * (L.patternBits + 1)
  queryActive row := start + L.patternWidth + row * (L.queryBits + 1)
  signBit row j b := start + row * (L.patternBits + 1) + (1 + 2 * j + b)
  powerBit row j b := start + L.patternWidth + row * (L.queryBits + 1) + (1 + 2 * j + b)

/-- The field addresses of a child table are computable in polynomial time from its layout and
start. -/
theorem recoveryChildFieldsDirectory {L : List Bool → SignMergePairLayout}
    (hs : DirectoryNat (fun x => (L x).slots))
    (hp : DirectoryNat (fun x => (L x).patternBits)) (he : DirectoryNat (fun x => (L x).queryBits))
    {start : List Bool → ℕ} (hStart : DirectoryNat start) :
    RecoveryMatrixFieldDirectory (fun x => recoveryChildFields (L x) (start x)) := by
  let p := hp.add (.constant 1)
  let e := he.add (.constant 1)
  let x := hStart.add (hs.mul p)
  let bit {j b : List Bool → ℕ} (hj : DirectoryNat j) (hb : DirectoryNat b) :=
    ((DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul hj)).add hb
  exact {
    patternActive := fun hx hr => (hStart.comp hx).add (hr.mul (p.comp hx))
    queryActive := fun hx hr => (x.comp hx).add (hr.mul (e.comp hx))
    signBit := fun hx hr hj hb => ((hStart.comp hx).add (hr.mul (p.comp hx))).add (bit hj hb)
    powerBit := fun hx hr hj hb => ((x.comp hx).add (hr.mul (e.comp hx))).add (bit hj hb) }

/-- Build the left and right child character matrices from their packed tables. -/
abbrev recoveryChildMatrices (L : SignMergePairLayout) (k : ℕ) : LayerSchedule :=
  let A := recoveryMatrixFrame L.seed L.q k L.slots (recoveryChildFields L 0)
  recoveryMatrixFrame A L.q k L.slots (recoveryChildFields L (matrixBitWidth L.q + L.childWidth))

/-- Swap the two packed child matrix prefixes to put them in tensor-product operand order. -/
def recoveryTensorMatrixSwapGate (q wire : ℕ) : AddressedGate :=
  let W := matrixBitWidth q
  if wire < W then .copy (W + wire) else .copy (wire - W)

/-- The two child character matrices are multiplied as a row-major tensor. -/
abbrev recoveryTensorMatrixFrame (L : SignMergePairLayout) (k : ℕ) : LayerSchedule :=
  let C := recoveryChildMatrices L k
  let K := signTensorWordMatrix L.q L.slots L.slots
  C.routeInto (K.carryAlong L.seed.width)
    (K.carryRoute (recoveryTensorMatrixSwapGate L.q)
      (fun i => .copy (2 * matrixBitWidth L.q + i)))

/-- Retain the computed tensor matrix, the original child data and a final false sentinel. -/
def recoveryTensorQueryCarry (L : SignMergePairLayout) (i : ℕ) : AddressedGate :=
  let W := (signTensorWordMatrix L.q L.slots L.slots).width
  if i < matrixBitWidth L.q then .copy i
  else if i < matrixBitWidth L.q + L.seed.width then .copy (W + (i - matrixBitWidth L.q))
  else .constant false

/-- The query tensor's record keeps activity first and the exponents in left-to-right order. -/
abbrev recoveryTensorQueryFrame (L : SignMergePairLayout) (k : ℕ) : LayerSchedule :=
  let T := recoveryTensorMatrixFrame L k
  let W := (signTensorWordMatrix L.q L.slots L.slots).width
  let K := L.queryTensor
  T.routeInto (K.carryAlong (matrixBitWidth L.q + L.seed.width + 1))
    (K.carryRoute (signMergePairSlices (W + L.patternWidth) L.childWidth L.queryWidth)
      (recoveryTensorQueryCarry L))

/-- Outside the candidate square use the known-false sentinel. -/
def recoveryTensorActive (L : SignMergePairLayout) (row : ℕ) : ℕ :=
  if row < L.slots * L.slots then row * L.parentQueryBits
  else L.queryTensor.width + (matrixBitWidth L.q + L.seed.width)

/-- Route chart coordinates into the candidate's contiguous subtree, padding with exponent zero. -/
def recoveryTensorExponent (L : SignMergePairLayout) (first row bit : ℕ) : ℕ :=
  if row < L.slots * L.slots ∧ 2 * first ≤ bit ∧ bit - 2 * first < L.queryBits + L.queryBits then
    row * L.parentQueryBits + 1 + (bit - 2 * first)
  else L.queryTensor.width + (matrixBitWidth L.q + L.seed.width)

/-- The pair reads only the carried chart word bank, never the earlier coordinate polynomials. -/
noncomputable def recoveryTensorCramer (L : SignMergePairLayout) (k t c m D first wordStart : ℕ)
    : LayerSchedule :=
  recoveryPreparedCramer (recoveryTensorQueryFrame L k) L.q t c m D
    L.queryTensor.width
    (L.queryTensor.width + (matrixBitWidth L.q + (2 * L.childWidth + wordStart)))
    (recoveryTensorActive L) (recoveryTensorExponent L first)

/-- Existing exact stable compaction is the last part of the pair schedule. -/
noncomputable def recoveryTensorPair (L : SignMergePairLayout) (k t c m D first wordStart : ℕ)
    : LayerSchedule :=
  signMergePairSchedule L (recoveryTensorCramer L k t c m D first wordStart) AddressedGate.copy

end RelativizedClasses
