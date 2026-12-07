import SchubertSandwich.PolynomialSystems.DecoderEncoding.BinaryWidth
import SchubertSandwich.PolynomialSystems.DecoderEncoding.FixedBits
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.DirectoryNatArithmetic

/-! # Decode the short binary fields in a quantifier-elimination shape -/

namespace PolynomialSystems

open Complexity RelativizedClasses

local notation "fieldOf" => PolynomialSystems.naturalField
local notation "polarityOf" => PolynomialSystems.polarityBit

/-- The unary length prefix of the first binary shape field. -/
def qeFieldLength (word : List Bool) : ℕ := (word.takeWhile id).length

/-- Read just the little-endian digits of the first shape field. -/
def qeFieldBits (word : List Bool) : List Bool :=
  (word.drop (qeFieldLength word + 1)).take (qeFieldLength word)

/-- Skip the first length prefix and its binary digits. -/
def qeFieldTail (word : List Bool) : List Bool :=
  word.drop (2 * qeFieldLength word + 1)

/-- Extracting a binary field takes polynomial time even on malformed headers. -/
theorem qeFieldBits_mem_FP : qeFieldBits ∈ FP := by
  let width := UnaryFn.leadingTrueLength id_mem_FP
  exact take_mem_FP (drop_mem_FP id_mem_FP (width.add (UnaryFn.const 1))) width

/-- Skipping a shape field is bounded by the available binary prefix. -/
theorem qeFieldTail_mem_FP : qeFieldTail ∈ FP :=
  drop_mem_FP id_mem_FP
    (((UnaryFn.const 2).mul (UnaryFn.leadingTrueLength id_mem_FP)).add (UnaryFn.const 1))

private theorem qeFieldLength_code (n : ℕ) (rest : List Bool) :
    qeFieldLength (fieldOf n ++ rest) = n.log2 + 1 := by
  have countTrue (width : ℕ) (suffix : List Bool) :
      ((List.replicate width true ++ false :: suffix).takeWhile id).length = width := by
    induction width with
    | zero => simp
    | succ width _ => simp [List.replicate_succ]
  unfold qeFieldLength
  change (((List.replicate (n.log2 + 1) true ++
    false :: (PolynomialSystems.fixedNatBits) (n.log2 + 1) n) ++ rest).takeWhile id).length = _
  simpa only [List.append_assoc, List.cons_append] using
    countTrue (n.log2 + 1) ((PolynomialSystems.fixedNatBits) (n.log2 + 1) n ++ rest)

/-- Reading a canonical field returns the exact fixed-width digits. -/
theorem qeFieldBits_code (n : ℕ) (rest : List Bool) :
    qeFieldBits (fieldOf n ++ rest) = Nat.toBitsLE (n.log2 + 1) n := by
  rw [qeFieldBits, qeFieldLength_code]
  let leftField := List.replicate (n.log2 + 1) true ++ [false]
  let digits := Nat.toBitsLE (n.log2 + 1) n
  have hprefix : leftField.length = n.log2 + 1 + 1 := by simp [leftField]
  have hdigits : digits.length = n.log2 + 1 := Nat.length_toBitsLE _ _
  have hlist : fieldOf n ++ rest = leftField ++ (digits ++ rest) := by
    change (List.replicate (n.log2 + 1) true ++
      false :: (PolynomialSystems.fixedNatBits) (n.log2 + 1) n) ++ rest = _
    rw [qeFixedBits_toBitsLE]
    simp [leftField, digits, List.append_assoc]
  rw [hlist, List.drop_left' hprefix, List.take_left' hdigits]
/-- Decoding a canonical field returns the natural that was written. -/
theorem qeFieldValue_code (n : ℕ) (rest : List Bool) :
    Nat.fromBitsLE (qeFieldBits (fieldOf n ++ rest)) = n := by
  rw [qeFieldBits_code, Nat.fromBitsLE_toBitsLE]
  rw [qeBinaryWidth_eq]
  exact (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

/-- Skipping a canonical field exposes exactly the suffix. -/
theorem qeFieldTail_code (n : ℕ) (rest : List Bool) : qeFieldTail (fieldOf n ++ rest) = rest := by
  rw [qeFieldTail, qeFieldLength_code]
  have length : (fieldOf n).length = 2 * (n.log2 + 1) + 1 := by
    change (List.replicate (n.log2 + 1) true ++
      false :: (PolynomialSystems.fixedNatBits) (n.log2 + 1) n).length = _
    simp only [qeFixedBits_toBitsLE, List.length_append, List.length_replicate,
      List.length_cons, Nat.length_toBitsLE]
    omega
  rw [List.drop_left' length]

/-- Drop the one-bit quantifier tag preceding a block width. -/
def qeBlockData (word : List Bool) : List Bool := word.drop 1

/-- The remaining binary shape fields after one prefix block. -/
def qeBlockTail (word : List Bool) : List Bool := qeFieldTail (qeBlockData word)

/-- The next quantifier width is another self-delimiting field. -/
def qeBlockWidth (word : List Bool) : List Bool := qeFieldBits (qeBlockData word)

/-- Dropping the quantifier tag takes polynomial time. -/
theorem qeBlockData_mem_FP : qeBlockData ∈ FP := drop_mem_FP id_mem_FP (UnaryFn.const 1)

/-- Skipping the quantifier tag and its self-delimiting width takes polynomial time. -/
theorem qeBlockTail_mem_FP : qeBlockTail ∈ FP :=
  mem_FP_comp qeBlockData_mem_FP qeFieldTail_mem_FP

/-- Reading the binary digits of the first block width takes polynomial time. -/
theorem qeBlockWidth_mem_FP : qeBlockWidth ∈ FP :=
  mem_FP_comp qeBlockData_mem_FP qeFieldBits_mem_FP

/-- Read one quantifier tag and its width before proceeding to the next field. -/
def qeBlock (word : List Bool) : RealQuantifier × ℕ :=
  (if word.headD false then .forall' else .exists', Nat.fromBitsLE (qeBlockWidth word))

/-- A canonical block's tag and width are decoded without consulting the suffix. -/
theorem qeBlock_code (q : RealQuantifier) (n : ℕ) (rest : List Bool) :
    qeBlock (polarityOf q :: (fieldOf n ++ rest)) = (q, n) := by
  have polarity : (if polarityOf q then RealQuantifier.forall' else .exists') = q := by
    cases q <;> rfl
  change ((if polarityOf q then RealQuantifier.forall' else .exists'),
    Nat.fromBitsLE (qeFieldBits (fieldOf n ++ rest))) = (q, n)
  rw [polarity, qeFieldValue_code]

/-- The remaining input begins exactly beyond the canonical quantifier block. -/
theorem qeBlockTail_code (q : RealQuantifier) (n : ℕ) (rest : List Bool) :
    qeBlockTail (polarityOf q :: (fieldOf n ++ rest)) = rest := by
  exact qeFieldTail_code n rest

end PolynomialSystems
