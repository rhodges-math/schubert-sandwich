import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleRouting
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Sum
import Mathlib.Data.Matrix.Mul

/-! # Fixed-width matrix product banks and routing -/

namespace RelativizedClasses

open Matrix

/-- A matrix uses the same padded dimension as the number of bits in a word. -/
abbrev MatrixWord (q : ℕ) := Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) (ZMod (2 ^ (2 ^ q)))

/-- Pack a pair of matrix coordinates as a row address followed by a column address. -/
def matrixCell {n : ℕ} (i j : Fin n) : Fin (n * n) :=
  ⟨i.val * n + j.val, block_address_lt i j⟩

/-- Pack the contributing inner index after the output cell address. -/
def matrixTerm {n : ℕ} (i j k : Fin n) : Fin ((n * n) * n) :=
  ⟨(matrixCell i j).val * n + k.val, block_address_lt (matrixCell i j) k⟩

/-- Each entry of the source bank stores the two corresponding words. -/
abbrev matrixProductSource (q : ℕ) : LayerSchedule :=
  bitSource ((2 ^ q * 2 ^ q) * (2 * 2 ^ q))

/-- Product arms are indexed by the output cell and the summation index. -/
abbrev matrixProductArms (q : ℕ) : LayerSchedule :=
  (productSchedule q).replicate ((2 ^ q * 2 ^ q) * 2 ^ q)

/-- There is one balanced sum per output cell. -/
abbrev matrixProductSums (q : ℕ) : LayerSchedule :=
  (wordSumSchedule q).replicate (2 ^ q * 2 ^ q)

/-- Store each matrix word at its designated source address. -/
def matrixProductInputs {q : ℕ} (a b : MatrixWord q)
    (wire : Fin (matrixProductSource q).literalCount) : Bool :=
  let n := 2 ^ q
  let c := wire.val / (2 * n)
  have hn : 0 < n := Nat.two_pow_pos _
  have hc : c < n * n := (Nat.div_lt_iff_lt_mul (by omega)).mpr wire.isLt
  let i : Fin n := ⟨c / n, (Nat.div_lt_iff_lt_mul hn).mpr hc⟩
  let j : Fin n := ⟨c % n, Nat.mod_lt _ hn⟩
  carryInputs (modularBit (a i j)) (modularBit (b i j))
    ⟨wire.val % (2 * n), Nat.mod_lt _ (by omega)⟩

/-- Read the two factors for each product arm from their respective matrix cells. -/
def matrixProductArmRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let arm := wire / (productSchedule q).width
  let localBit := wire % (productSchedule q).width
  let outputCell := arm / n
  let inner := arm % n
  if localBit < n then .copy (((outputCell / n) * n + inner) * (2 * n) + localBit)
  else if localBit < 2 * n then
    .copy ((inner * n + outputCell % n) * (2 * n) + localBit)
  else .constant false

/-- Route each product to the low word of its summation register block. -/
def matrixProductSumRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let c := wire / (wordSumSchedule q).width
  let bankWire := wire % (wordSumSchedule q).width
  let inner := bankWire / (carryAdderSchedule q).width
  let localBit := bankWire % (carryAdderSchedule q).width
  if localBit < n then
    .copy ((c * n + inner) * (productSchedule q).width + localBit)
  else .constant false

/-- Matrix multiplication uses disjoint modular product banks followed by
disjoint balanced summation banks. -/
abbrev matrixProductSchedule (q : ℕ) : LayerSchedule :=
  ((matrixProductSource q).routeInto (matrixProductArms q) (matrixProductArmRoute q)).routeInto
    (matrixProductSums q) (matrixProductSumRoute q)

end RelativizedClasses
