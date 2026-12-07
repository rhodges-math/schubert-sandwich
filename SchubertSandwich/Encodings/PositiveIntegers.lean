import SchubertSandwich.Encodings.IntEncode
import Complexitylib.Classes.P.Cobham.Internal.Reverse

/-!
# Self-delimiting positive integers

An integer with `b` significant binary digits is written as `b` true bits, a false delimiter,
and its most-significant-first digits. Bounded parsing checks the exact re-encoded token,
so leading zeros, truncation and values clipped at the computational cap are rejected.
-/

namespace Encodings

open Complexity

/-- The unary digit-count prefix, delimiter and significant big-endian digits of an integer. -/
def positiveIntCode (value : ℕ) : List Bool :=
  List.replicate value.bits.length true ++ false :: value.bits.reverse

/-- The number of true symbols preceding the first false delimiter. -/
def positivePrefixLength (code : List Bool) : ℕ := (code.takeWhile id).length

/-- The declared big-endian digit block, with missing trailing bits left absent. -/
def positiveDigits (code : List Bool) : List Bool :=
  (code.drop (positivePrefixLength code + 1)).take (positivePrefixLength code)

/-- The unconsumed suffix after the declared self-delimiting integer token. -/
def positiveRemainder (code : List Bool) : List Bool :=
  code.drop (2 * positivePrefixLength code + 1)

/-- Read the integer's digits up to a unary computational cap. -/
def positiveValueBound (cap : ℕ) (code : List Bool) : ℕ :=
  min (Nat.fromBitsLE (positiveDigits code).reverse) cap

/-- A positive token is accepted only when re-encoding agrees with its exact source. -/
def PositiveToken (cap : ℕ) (code : List Bool) : Prop :=
  0 < positiveValueBound cap code ∧
    code = positiveIntCode (positiveValueBound cap code) ++ positiveRemainder code

/-- Removing a declared token never increases the remaining stream length. -/
theorem positiveRemainder_length_le (code : List Bool) :
    (positiveRemainder code).length ≤ code.length := by
  simp only [positiveRemainder, List.length_drop]
  omega

/-- The positive-integer code uses twice its significant digit count plus one delimiter bit. -/
theorem length_positiveIntCode (value : ℕ) :
    (positiveIntCode value).length = 2 * value.bits.length + 1 := by
  simp only [positiveIntCode, List.length_append, List.length_replicate,
    List.length_cons, List.length_reverse]
  omega

/-- A declared unary width stops precisely at the false delimiter. -/
theorem positivePrefixLength_header (width : ℕ) (tail : List Bool) :
    positivePrefixLength (List.replicate width true ++ false :: tail) = width := by
  simp [positivePrefixLength]

/-- Appending a stream tail leaves the integer token's declared width unchanged. -/
theorem positivePrefixLength_code_append (value : ℕ) (tail : List Bool) :
    positivePrefixLength (positiveIntCode value ++ tail) = value.bits.length := by
  simp only [positiveIntCode, List.append_assoc, List.cons_append,
    positivePrefixLength_header]

/-- The declared digit block of an encoded token is its significant big-endian expansion. -/
theorem positiveDigits_code_append (value : ℕ) (tail : List Bool) :
    positiveDigits (positiveIntCode value ++ tail) = value.bits.reverse := by
  rw [positiveDigits, positivePrefixLength_code_append]
  simp [positiveIntCode, List.drop_append]

/-- Parsing a complete token consumes precisely that token and preserves the following stream. -/
theorem positiveRemainder_code_append (value : ℕ) (tail : List Bool) :
    positiveRemainder (positiveIntCode value ++ tail) = tail := by
  rw [positiveRemainder, positivePrefixLength_code_append, ← length_positiveIntCode]
  exact List.drop_left

/-- A canonical token decodes to its integer, truncated only at the chosen cap. -/
theorem positiveValueBound_code_append (cap value : ℕ) (tail : List Bool) :
    positiveValueBound cap (positiveIntCode value ++ tail) = min value cap := by
  rw [positiveValueBound, positiveDigits_code_append, List.reverse_reverse, Nat.fromBitsLE_bits]

/-- Every positive encoded integer within the cap is accepted with any following stream. -/
theorem positiveToken_code_append {cap value : ℕ} (hvalue : 0 < value) (hcap : value ≤ cap)
    (tail : List Bool) : PositiveToken cap (positiveIntCode value ++ tail) := by
  simp only [PositiveToken, positiveValueBound_code_append, min_eq_left hcap,
    positiveRemainder_code_append]
  exact ⟨hvalue, True.intro⟩

/-- Encoding a unary polynomial-time integer is polynomial-time. -/
theorem positiveIntCode_mem_FP {value : List Bool → ℕ} (hvalue : UnaryFn value) :
    (fun z => positiveIntCode (value z)) ∈ FP := by
  have hbits := bits_mem_FP hvalue
  exact Cobham.appendFn_mem_FP ((UnaryFn.length hbits).replicate_mem_FP true)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (mem_FP_comp hbits reverse_mem_FP))

/-- Reading the declared digit count is polynomial-time in unary. -/
theorem positivePrefixLength_unary {code : List Bool → List Bool} (hcode : code ∈ FP) :
    UnaryFn fun z => positivePrefixLength (code z) :=
  UnaryFn.leadingTrueLength hcode

/-- Extracting the declared digit block is polynomial-time. -/
theorem positiveDigits_mem_FP {code : List Bool → List Bool} (hcode : code ∈ FP) :
    (fun z => positiveDigits (code z)) ∈ FP := by
  have hwidth := positivePrefixLength_unary hcode
  exact take_mem_FP (drop_mem_FP hcode (hwidth.add (UnaryFn.const 1))) hwidth

/-- Dropping a self-delimiting token is polynomial-time, including malformed strings. -/
theorem positiveRemainder_mem_FP {code : List Bool → List Bool} (hcode : code ∈ FP) :
    (fun z => positiveRemainder (code z)) ∈ FP :=
  drop_mem_FP hcode (((UnaryFn.const 2).mul (positivePrefixLength_unary hcode)).add
    (UnaryFn.const 1))

/-- Bounded token values are polynomial-time unary numbers. -/
theorem positiveValueBound_unary {cap : List Bool → ℕ} {code : List Bool → List Bool}
    (hcap : UnaryFn cap) (hcode : code ∈ FP) :
    UnaryFn fun z => positiveValueBound (cap z) (code z) :=
  UnaryFn.fromBitsLE_min (mem_FP_comp (positiveDigits_mem_FP hcode) reverse_mem_FP) hcap

/-- Exact positive-token validation is polynomial-time without an additional witness. -/
theorem positiveToken_fpPred {cap : List Bool → ℕ} {code : List Bool → List Bool}
    (hcap : UnaryFn cap) (hcode : code ∈ FP) :
    FPPred fun z => PositiveToken (cap z) (code z) := by
  have hvalue := positiveValueBound_unary hcap hcode
  have hcanonical := LinearProgramming.FPPred.eqString hcode
    (Cobham.appendFn_mem_FP (positiveIntCode_mem_FP hvalue) (positiveRemainder_mem_FP hcode))
  exact ((FPPred.lt (UnaryFn.const 0) hvalue).and hcanonical).of_iff fun _ => Iff.rfl

end Encodings
