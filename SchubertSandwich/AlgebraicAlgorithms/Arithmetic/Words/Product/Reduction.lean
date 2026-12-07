import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.SeedLayer
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelWordArithmetic
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.LayerTail
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.LayerSubschedule

/-! # Balanced addition rounds for a product of two fixed-width words -/

namespace RelativizedClasses

open LinearProgramming

/-- The adder on modular bits adds the corresponding elements of the word ring. -/
theorem carryAdder_modularBit {q : ℕ} (x y : ZMod (2 ^ (2 ^ q))) (i : Fin (2 ^ q)) :
    (carryAdderSchedule q).circuit.eval (carryInputs (modularBit x) (modularBit y)) i =
      modularBit (x + y) i := by
  rw [carryAdder_eval, ← modularWord_eq_ofFn, ← modularWord_eq_ofFn]
  have hlen : (modularWord (2 ^ q) x).length = (modularWord (2 ^ q) y).length := by simp
    [modularWord]
  rw [← lookaheadAdd_eq_addBitsLE _ _ _ hlen, lookaheadAdd_modularWord, modularWord_eq_ofFn]
  simp [i.isLt]

/-- After a balanced reduction round, the left operand of each block comes from the
previous block with twice its index, taken cyclically within the bank. -/
def productLeftBlock {n : ℕ} (b : Fin n) : Fin n :=
  ⟨(2 * b.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt b.isLt)⟩

/-- The next block supplies the right operand of the addition. -/
def productRightBlock {n : ℕ} (b : Fin n) : Fin n :=
  ⟨(2 * b.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt b.isLt)⟩

/-- A level of the reduction assigns each register its two-child sum in the word ring. -/
def wordProductLevel {n : ℕ} (x y : ZMod (2 ^ n)) : ℕ → Fin n → ZMod (2 ^ n)
  | 0, b => shiftedMultiplicand x y b
  | level + 1, b => wordProductLevel x y level (productLeftBlock b) +
      wordProductLevel x y level (productRightBlock b)

/-- Copy the two operand prefixes into one adder block. -/
def productRewireGate (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let width := (carryAdderSchedule q).width
  let b := wire / width
  let k := wire % width
  if k < n then .copy ((2 * b) % n * width + k)
  else if k < 2 * n then .copy ((2 * b + 1) % n * width + (k - n))
  else .constant false

/-- Each reduction period starts with a rewire and runs all the adders independently. -/
def productReductionGate (q step wire : ℕ) : AddressedGate :=
  let adders := (carryAdderSchedule q).replicate (2 ^ q)
  let offset := step % (adders.depth + 1)
  if offset = 0 then productRewireGate q wire else adders.gate (offset - 1) wire

/-- A multiplication circuit with logarithmically many rounds of the checked adder. -/
abbrev productSchedule (q : ℕ) : LayerSchedule :=
  (productSeedSchedule q).append (q * ((carryAdderSchedule q).depth + 1)) (2 ^ q)
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (productSeedSchedule q).literalCount_le)
    (productReductionGate q)

/-- The register layout gives polynomial width in the number of operand bits. -/
theorem productSchedule_width_le (q : ℕ) : (productSchedule q).width ≤ 2 ^ (3 * q + 4) := by
  have h := Nat.mul_le_mul_left (2 ^ q) (carryAdder_width_le q)
  rw [← Nat.pow_add] at h
  change (productSchedule q).width ≤ 2 ^ (q + (2 * q + 4)) at h
  rwa [show q + (2 * q + 4) = 3 * q + 4 by omega] at h

/-- There is one initialization layer, then one rewire and one adder per round. -/
theorem productSchedule_depth (q : ℕ) : (productSchedule q).depth = 1 + q * (2 * q + 9) := by
  change 1 + q * ((carryAdderSchedule q).depth + 1) = _
  rw [carryAdder_depth]

end RelativizedClasses
