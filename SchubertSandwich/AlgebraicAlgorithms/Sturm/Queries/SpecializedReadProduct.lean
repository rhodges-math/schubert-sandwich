import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadFactors
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.BankDirectory

/-! # Multiplying the two-bit representation of a sign -/

namespace RelativizedClasses

open Complexity

/-- The first bit is presence and the second is positivity. -/
def sturmSignBit (a : SignType) (bit : Fin 2) : Bool :=
  if bit.val = 0 then (sturmOptionalSign a).isSome else (sturmOptionalSign a).getD false

/-- Select the layer and wire operation in the circuit multiplying two encoded signs. -/
def sturmSignProductGate (r i : ℕ) : AddressedGate :=
  if r = 0 then
    if i = 0 then .conj 0 2 else if i = 1 then .conj 1 3 else if i = 2 then .neg 1 else .neg 3
  else if i = 0 then .copy 0
  else if r = 1 then
    if i = 1 then .copy 1 else if i = 2 then .conj 2 3 else .constant false
  else if r = 2 then
    if i = 1 then .disj 1 2 else .constant false
  else if i = 1 then .conj 0 1 else .constant false

/-- Keep the conjunction of presence bits and test equality of the two positive bits. -/
abbrev sturmSignProductSchedule : LayerSchedule where
  literalCount := 4
  resultCount := 2
  width := 4
  depth := 4
  literalCount_le := le_rfl
  resultCount_le := by decide
  gate := sturmSignProductGate

/-- The sign multiplication circuit returns the encoding of the product of the two input signs. -/
theorem sturmSignProductSchedule_eval (a b : SignType) (i : Fin 2) :
    sturmSignProductSchedule.circuit.eval (carryInputs (sturmSignBit a) (sturmSignBit b)) i =
      sturmSignBit (a * b) i := by
  cases a <;> cases b <;> fin_cases i <;> decide

/-- The fixed sign multiplication needs only Boolean gates on its four wires. -/
theorem sturmSignProductDirectory : LayerDirectory (fun _ => sturmSignProductSchedule) := by
  let c := DirectoryNat.constant
  refine ⟨c 4, c 2, c 4, c 4, ?_⟩
  intro shape layer wire _ hr hi
  let constant := DirectoryGate.constant false
  let a := hi.eq (c 0)
  let b := hi.eq (c 1)
  let d := hi.eq (c 2)
  exact .branch (hr.eq (c 0))
    (.branch a (.conj (c 0) (c 2)) (.branch b (.conj (c 1) (c 3)) (.branch d (.neg (c 1))
      (.neg (c 3)))))
    (.branch a (.copy (c 0))
      (.branch (hr.eq (c 1)) (.branch b (.copy (c 1)) (.branch d (.conj (c 2) (c 3)) constant))
        (.branch (hr.eq (c 2)) (.branch b (.disj (c 1) (c 2)) constant)
          (.branch b (.conj (c 0) (c 1)) constant))))

/-- All sign factors are reduced by a balanced tree. -/
abbrev sturmSignReduction (q : ℕ) : LayerSchedule := encodedProductBank 2 q sturmSignProductSchedule
    rfl

/-- Encode the factors as records for the balanced sign-product circuit with unit padding. -/
def sturmSignReductionInputs {q : ℕ} (factors : ℕ → SignType) :
    Fin (sturmSignReduction q).literalCount → Bool :=
  encodedProductInputs sturmSignProductSchedule rfl sturmSignBit factors 1

/-- The balanced reduction returns the encoded product of the `2^q` designated factors. -/
theorem sturmSignReduction_eval {q : ℕ} (factors : ℕ → SignType) (i : Fin 2) :
    (sturmSignReduction q).circuit.eval (sturmSignReductionInputs factors) i =
      sturmSignBit (((List.range (2 ^ q)).map factors).prod) i :=
  encodedProductBank_eval (by decide) sturmSignProductSchedule rfl rfl sturmSignBit factors 1
    sturmSignProductSchedule_eval i

/-- The balanced sign reduction has a polynomial-time directory from its unary exponent. -/
theorem sturmSignReductionDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => sturmSignReduction (q x)) :=
  sturmSignProductDirectory.encodedProductBank (DirectoryNat.constant 2) hq (fun _ => rfl)

end RelativizedClasses
