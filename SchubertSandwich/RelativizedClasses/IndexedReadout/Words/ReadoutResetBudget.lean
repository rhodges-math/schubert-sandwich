import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutCapacity
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.PackedReadoutController
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! # A compactly computed polynomial workspace budget -/

namespace RelativizedClasses

open Complexity

private theorem pow_le_pow_exponent {base a b : ℕ} (positive : 1 ≤ base) (order : a ≤ b) :
    base ^ a ≤ base ^ b :=
  Nat.pow_le_pow_right (by omega) order

/-- A fixed polynomial in word length grows at most as one fixed power of any bounding scale. -/
theorem registerPolynomial_bound (cost : Polynomial ℕ) (scaleFactor : ℕ) :
    ∃ coefficient exponent : ℕ, 0 < coefficient ∧ ∀ scale : ℕ, 1 ≤ scale →
      ∀ wordLength ≤ scaleFactor * scale,
        cost.eval wordLength ≤ coefficient * scale ^ exponent := by
  induction cost using Polynomial.induction_on' with
  | add a b ia ib =>
    obtain ⟨A, p, Apos, ah⟩ := ia
    obtain ⟨B, q, Bpos, bh⟩ := ib
    refine ⟨A + B, max p q, by omega, fun scale positive width widths => ?_⟩
    rw [Polynomial.eval_add, Nat.add_mul]
    exact Nat.add_le_add
      ((ah scale positive width widths).trans (Nat.mul_le_mul_left _
        (pow_le_pow_exponent positive (le_max_left _ _))))
      ((bh scale positive width widths).trans (Nat.mul_le_mul_left _
        (pow_le_pow_exponent positive (le_max_right _ _))))
  | monomial degree coefficient =>
    refine ⟨coefficient * scaleFactor ^ degree + 1, degree, by omega,
      fun scale positive width widths => ?_⟩
    rw [Polynomial.eval_monomial, Nat.add_mul, Nat.one_mul]
    calc
      _ ≤ coefficient * (scaleFactor * scale) ^ degree :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left widths _)
      _ = coefficient * scaleFactor ^ degree * scale ^ degree := by ring
      _ ≤ _ := Nat.le_add_right _ _

/-- A fixed exponent can be evaluated on binary words by polynomial-time multiplication. -/
theorem binaryAddressPow_mem_FP {f : List Bool → List Bool} (computes : f ∈ FP) (power : ℕ) :
    (fun word => (Nat.fromBitsLE (f word) ^ power).bits) ∈ FP := by
  induction power with
  | zero => exact constFn_mem_FP ((1 : ℕ).bits)
  | succ power earlier =>
    refine mem_FP_of_eq (binaryAddressMul_mem_FP earlier computes) fun word => ?_
    rw [Nat.fromBitsLE_bits, pow_succ]

/-- The shared reset capacity is written in compact binary before the one unary expansion. -/
def readoutResetCapacityCode (coefficient exponent : ℕ) (packet : List Bool) : List Bool :=
  (coefficient * readoutCapacityScale (pairFst packet) (pairSnd packet) ^ exponent).bits

/-- Computing the fixed power workspace bound in binary takes polynomial time. -/
theorem readoutResetCapacityCode_mem_FP (coefficient exponent : ℕ) :
    readoutResetCapacityCode coefficient exponent ∈ FP := by
  have scale := readoutCapacityScale_mem_FP
  have power := binaryAddressPow_mem_FP scale exponent
  refine mem_FP_of_eq (binaryAddressMul_mem_FP (constFn_mem_FP coefficient.bits) power)
    fun packet => ?_
  simp [readoutResetCapacityCode, Nat.fromBitsLE_bits]

/-- The binary reset word gives the fixed power of the circuit workspace scale. -/
theorem readoutResetCapacityCode_exact (coefficient exponent : ℕ) (circuit : ParallelBitCircuit)
    (shape : List Bool) (index : ℕ) :
    Nat.fromBitsLE (readoutResetCapacityCode coefficient exponent
      (pair (pair shape index.bits) circuit.dimensions)) =
      coefficient * readoutWorkspaceScale circuit shape ^ exponent := by
  rw [readoutResetCapacityCode, Nat.fromBitsLE_bits, pairFst_pair, pairSnd_pair,
    readoutCapacityScale_code]

/-- The parked first round starts with the active flag followed by the initial read request. -/
def initialPackedReadoutFrame (packet : List Bool) : List Bool :=
  false :: prepareReadoutFrame (pairFst packet) (pairSnd packet)

/-- Preparing the active state from the header and dimensions takes polynomial time. -/
theorem initialPackedReadoutFrame_mem_FP : initialPackedReadoutFrame ∈ FP :=
  mem_FP_comp prepareReadoutFrame_mem_FP (Cobham.cons_mem_FP false)

/-- The starting packed frame requests the chosen output over an empty stack. -/
theorem initialPackedReadoutFrame_exact (circuit : ParallelBitCircuit) (shape : List Bool)
    (index : Fin circuit.resultCount) :
    initialPackedReadoutFrame (pair (pair shape index.val.bits) circuit.dimensions) =
      packedReadoutFrame (readoutEnvironment circuit shape index.val)
        (.read circuit.depth (Fin.castLE circuit.resultCount_le index) []) := by
  unfold initialPackedReadoutFrame
  rw [pairFst_pair, pairSnd_pair, prepareReadoutFrame_code]
  simp [packedReadoutFrame, finalReadoutWord, ParallelReadState.code, readoutEnvironment]

end RelativizedClasses
