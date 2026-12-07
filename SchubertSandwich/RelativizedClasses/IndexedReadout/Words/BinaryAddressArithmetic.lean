import SchubertSandwich.Encodings.NaturalBinaryOutput

/-! # Compact arithmetic on binary tape and circuit addresses -/

namespace RelativizedClasses

open Complexity Encodings LinearProgramming

/-- Saturating predecessor with canonical little-endian output. -/
def binaryAddressPred (bits : List Bool) : List Bool :=
  (Nat.fromBitsLE bits - 1).bits

/-- The predecessor of a binary address is computable without a unary expansion. -/
theorem binaryAddressPred_mem_FP : binaryAddressPred ∈ FP := by
  let width := fun data : List Bool => data.length + 2
  have hw : UnaryFn width := (UnaryFn.length id_mem_FP).add (UnaryFn.const 2)
  have ha := binaryValue_wordFn hw id_mem_FP (fun data => by dsimp [width]; omega)
  have hd := ha.sub (WordFn.const hw 1)
  have fits (data : List Bool) : Fits (width data) ((Nat.fromBitsLE data : ℤ) - 1) := by
    have upper : (Nat.fromBitsLE data : ℤ) < 2 ^ data.length := by
      exact_mod_cast Nat.fromBitsLE_lt_pow_length data
    have nonneg : 0 ≤ (Nat.fromBitsLE data : ℤ) := by positivity
    have pow_pos : (0 : ℤ) < 2 ^ data.length := by positivity
    unfold Fits width
    rw [show data.length + 2 - 1 = data.length + 1 by omega, pow_succ, abs_lt]
    omega
  refine mem_FP_of_eq (wordFn_toNat_bits_mem_FP hd fits) fun data => ?_
  simp only [binaryAddressPred]
  exact congrArg Nat.bits (Int.toNat_sub _ 1)

/-- Reading the predecessor of an already canonical address agrees with natural predecessor. -/
theorem binaryAddressPred_bits (address : ℕ) :
    binaryAddressPred address.bits = (address - 1).bits := by
  simp [binaryAddressPred, Nat.fromBitsLE_bits]

private theorem address_below_power (data : List Bool) {width : ℕ}
    (bound : data.length ≤ width) : (Nat.fromBitsLE data : ℤ) < 2 ^ width := by
  have powers := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) bound
  exact_mod_cast (Nat.fromBitsLE_lt_pow_length data).trans_le powers

/-- Comparing binary addresses is polynomial time in their bit widths. -/
theorem binaryAddressLt_fpPred {left right : List Bool → List Bool}
    (hl : left ∈ FP) (hr : right ∈ FP) :
    FPPred fun data => Nat.fromBitsLE (left data) < Nat.fromBitsLE (right data) := by
  let width := fun data => (left data).length + (right data).length + 2
  have hw : UnaryFn width :=
    ((UnaryFn.length hl).add (UnaryFn.length hr)).add (UnaryFn.const 2)
  have hl' := binaryValue_wordFn hw hl (fun data => by dsimp [width]; omega)
  have hr' := binaryValue_wordFn hw hr (fun data => by dsimp [width]; omega)
  have hfit (data : List Bool) : Fits (width data)
      ((Nat.fromBitsLE (left data) : ℤ) - (Nat.fromBitsLE (right data) : ℤ)) := by
    let bits := (left data).length + (right data).length
    have al := address_below_power (left data) (width := bits) (by dsimp [bits]; omega)
    have ar := address_below_power (right data) (width := bits) (by dsimp [bits]; omega)
    have nl : 0 ≤ (Nat.fromBitsLE (left data) : ℤ) := by positivity
    have nr : 0 ≤ (Nat.fromBitsLE (right data) : ℤ) := by positivity
    change |(Nat.fromBitsLE (left data) : ℤ) - (Nat.fromBitsLE (right data) : ℤ)| <
      2 ^ (bits + 2 - 1)
    rw [show bits + 2 - 1 = bits + 1 by omega, pow_succ, abs_lt]
    omega
  exact (FPPred.lt_of_wordFn hl' hr' hfit).of_iff fun _ => Int.ofNat_lt

/-- Adding two addresses and writing the binary numeral has polynomial cost. -/
theorem binaryAddressAdd_mem_FP {left right : List Bool → List Bool}
    (hl : left ∈ FP) (hr : right ∈ FP) :
    (fun data => (Nat.fromBitsLE (left data) + Nat.fromBitsLE (right data)).bits) ∈ FP := by
  let width := fun data => (left data).length + (right data).length + 2
  have hw : UnaryFn width :=
    ((UnaryFn.length hl).add (UnaryFn.length hr)).add (UnaryFn.const 2)
  have hl' := binaryValue_wordFn hw hl (fun data => by dsimp [width]; omega)
  have hr' := binaryValue_wordFn hw hr (fun data => by dsimp [width]; omega)
  have hfit (data : List Bool) : Fits (width data)
      ((Nat.fromBitsLE (left data) : ℤ) + (Nat.fromBitsLE (right data) : ℤ)) := by
    let bits := (left data).length + (right data).length
    have al := address_below_power (left data) (width := bits) (by dsimp [bits]; omega)
    have ar := address_below_power (right data) (width := bits) (by dsimp [bits]; omega)
    have nl : 0 ≤ (Nat.fromBitsLE (left data) : ℤ) := by positivity
    have nr : 0 ≤ (Nat.fromBitsLE (right data) : ℤ) := by positivity
    change |(Nat.fromBitsLE (left data) : ℤ) + (Nat.fromBitsLE (right data) : ℤ)| <
      2 ^ (bits + 2 - 1)
    rw [show bits + 2 - 1 = bits + 1 by omega, pow_succ, abs_lt]
    omega
  refine mem_FP_of_eq (wordFn_toNat_bits_mem_FP (hl'.add hr') hfit) fun data => ?_
  rw [← Int.natCast_add, Int.toNat_natCast]

/-- Multiplication of binary addresses writes a compact answer without expanding either operand. -/
theorem binaryAddressMul_mem_FP {left right : List Bool → List Bool}
    (hl : left ∈ FP) (hr : right ∈ FP) :
    (fun data => (Nat.fromBitsLE (left data) * Nat.fromBitsLE (right data)).bits) ∈ FP := by
  let width := fun data => (left data).length + (right data).length + 2
  have hw : UnaryFn width :=
    ((UnaryFn.length hl).add (UnaryFn.length hr)).add (UnaryFn.const 2)
  have hl' := binaryValue_wordFn hw hl (fun data => by dsimp [width]; omega)
  have hr' := binaryValue_wordFn hw hr (fun data => by dsimp [width]; omega)
  have hfit (data : List Bool) : Fits (width data)
      ((Nat.fromBitsLE (left data) : ℤ) * (Nat.fromBitsLE (right data) : ℤ)) := by
    have product := Nat.mul_lt_mul_of_lt_of_lt
      (Nat.fromBitsLE_lt_pow_length (left data)) (Nat.fromBitsLE_lt_pow_length (right data))
    rw [← pow_add] at product
    have bound : (Nat.fromBitsLE (left data) : ℤ) * (Nat.fromBitsLE (right data) : ℤ) <
        2 ^ ((left data).length + (right data).length) := by exact_mod_cast product
    have nonneg : 0 ≤ (Nat.fromBitsLE (left data) : ℤ) * (Nat.fromBitsLE (right data) : ℤ) :=
      mul_nonneg (by positivity) (by positivity)
    unfold Fits width
    rw [show (left data).length + (right data).length + 2 - 1 =
      (left data).length + (right data).length + 1 by omega, pow_succ, abs_of_nonneg nonneg]
    omega
  refine mem_FP_of_eq (wordFn_toNat_bits_mem_FP (hl'.mul hr') hfit) fun data => ?_
  rw [← Int.natCast_mul, Int.toNat_natCast]

end RelativizedClasses
