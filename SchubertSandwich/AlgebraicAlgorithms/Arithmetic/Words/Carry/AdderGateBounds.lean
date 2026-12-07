import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderTail

/-! # Direct gate encodings on the valid wire domain of a carry adder -/

namespace RelativizedClasses

open Complexity

/-- Every operand of this naturally addressed gate lies in the wire array. -/
def AddressedGate.operandsFit (g : AddressedGate) (width : ℕ) : Prop :=
  match g with
  | .constant _ => True
  | .copy i | .neg i => i < width
  | .conj i j | .disj i j => i < width ∧ j < width

/-- A gate word with canonical binary addresses. -/
def AddressedGate.word : AddressedGate → List Bool
  | .constant b => [false, false, b]
  | .copy i => [false, true, false] ++ i.bits
  | .neg i => [false, true, true] ++ i.bits
  | .conj i j => [true, false, false] ++ pair i.bits j.bits
  | .disj i j => [true, false, true] ++ pair i.bits j.bits

/-- A doubled column may cross a row boundary and still stays inside the next bank. -/
theorem carryWire_doubled_lt_width {n bank row col : ℕ} (hn : 0 < n)
    (bankFit : bank < 6) (rowFit : row < 2 * n) (colFit : col < 2 * n) :
    carryWire n bank row col < carryWidth n := by
  have rowProd : row * n < carryBankSize n :=
    Nat.mul_lt_mul_of_pos_right rowFit hn
  have colBound : 2 * n ≤ carryBankSize n := by
    unfold carryBankSize
    exact Nat.le_mul_of_pos_right _ hn
  have offset : row * n + col < 2 * carryBankSize n := by omega
  calc
    carryWire n bank row col < (bank + 2) * carryBankSize n := by
      unfold carryWire
      rw [Nat.add_mul]
      omega
    _ ≤ carryWidth n := Nat.mul_le_mul_right _ (by omega)

private theorem carryRow_lt (n wire : ℕ) (hn : 0 < n) :
    wire % carryBankSize n / n < 2 * n :=
  (Nat.div_lt_iff_lt_mul hn).2
    (Nat.mod_lt _ (Nat.mul_pos (Nat.mul_pos (by decide) hn) hn))

private theorem carryLoad_operandsFit {n wire : ℕ} (hn : 0 < n)
    (inside : wire < carryWidth n) : (carryLoadGate n wire).operandsFit (carryWidth n) := by
  have digit : wire % carryBankSize n % n < n := Nat.mod_lt _ hn
  have first : wire % carryBankSize n % n < carryWidth n :=
    digit.trans_le ((by omega : n ≤ 2 * n).trans (carry_inputs_le_width hn))
  have second : n + wire % carryBankSize n % n < carryWidth n :=
    (by omega : n + wire % carryBankSize n % n < 2 * n).trans_le (carry_inputs_le_width hn)
  unfold carryLoadGate
  dsimp only
  split <;> (try split) <;> simp [AddressedGate.operandsFit, inside, first, second]

private theorem carryFirst_operandsFit {n wire : ℕ} (hn : 0 < n)
    (inside : wire < carryWidth n) :
    (carryProductFirstGate n wire).operandsFit (carryWidth n) := by
  let row := wire % carryBankSize n / n
  let digit := wire % carryBankSize n % n
  have rowFit : row < 2 * n := carryRow_lt n wire hn
  have digitFit : digit < n := Nat.mod_lt _ hn
  have lower (bank : ℕ) (h : bank < 6) : carryWire n bank row (2 * digit) < carryWidth n :=
    carryWire_doubled_lt_width hn h rowFit (by omega)
  have upper (bank : ℕ) (h : bank < 6) :
      carryWire n bank row (2 * digit + 1) < carryWidth n :=
    carryWire_doubled_lt_width hn h rowFit (by omega)
  unfold carryProductFirstGate
  dsimp only
  split
  · exact inside
  · exact upper 1 (by decide)
  · exact ⟨upper 2 (by decide), lower 2 (by decide)⟩
  · exact ⟨upper 2 (by decide), lower 1 (by decide)⟩
  · trivial

private theorem carrySecond_operandsFit {n wire : ℕ} (hn : 0 < n)
    (inside : wire < carryWidth n) :
    (carryProductSecondGate n wire).operandsFit (carryWidth n) := by
  have other : carryWire n 3 (wire % carryBankSize n / n) (wire % carryBankSize n % n) <
      carryWidth n :=
    carryWire_lt_width (by decide) (by have := carryRow_lt n wire hn; omega) (Nat.mod_lt _ hn)
  unfold carryProductSecondGate
  dsimp only
  split <;> simp [AddressedGate.operandsFit, inside, other]

private theorem wordXor_operandsFit {n layer wire : ℕ} (hn : 0 < n)
    (inside : wire < carryWidth n) {left right : ℕ → ℕ}
    (lf : ∀ i < n, left i < carryWidth n) (rf : ∀ i < n, right i < carryWidth n) :
    (wordXorGate n left right layer wire).operandsFit (carryWidth n) := by
  have digit : wire % carryBankSize n % n < n := Nat.mod_lt _ hn
  have other := carryWire_lt_width (n := n) (bank := 5) (row := 0) (by decide) (by omega) digit
  unfold wordXorGate
  dsimp only
  split <;> (try split) <;> (try split) <;>
    simp [AddressedGate.operandsFit, inside, lf _ digit, rf _ digit, other]

private theorem carrySum_operandsFit {n phase wire : ℕ} (hn : 0 < n)
    (inside : wire < carryWidth n) : (carrySumGate n phase wire).operandsFit (carryWidth n) := by
  unfold carrySumGate
  split
  · exact wordXor_operandsFit hn inside
      (fun _ hi => hi.trans_le ((by omega : n ≤ 2 * n).trans (carry_inputs_le_width hn)))
      (fun i hi => (by omega : n + i < 2 * n).trans_le (carry_inputs_le_width hn))
  · split
    · exact wordXor_operandsFit hn inside
        (fun _ hi => carryWire_lt_width (by decide) (by omega) hi)
        (fun _ hi => carryWire_lt_width (by decide) (by omega) hn)
    · split
      · exact carryWire_lt_width (by decide) (by omega) ‹wire < n›
      · exact inside

end RelativizedClasses
