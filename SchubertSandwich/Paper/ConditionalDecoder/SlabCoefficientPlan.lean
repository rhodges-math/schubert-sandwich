import SchubertSandwich.Paper.ConditionalDecoder.SlabStaticLiteralRead

/-! # The literal resolver either returns a bit or names a preceding read -/

noncomputable section

namespace Sandwich

open PolynomialSystems MvPolynomial

/-- A literal is fixed, is the sign of a cleared prefix, or is one earlier digit. -/
inductive SlabLiteralRead (L : ℕ)
  | immediate (bit : Bool)
  | prefixNonzero
  | earlierDigit (index : Fin L)

/-- Only preceding table entries occur in the interpretation of a valid request. -/
def SlabLiteralRead.value {L : ℕ} (s : ℕ) (a : Fin L → Bool) : SlabLiteralRead L → Bool
  | .immediate bit => bit
  | .prefixNonzero => decide (∃ r : Fin L, r.val + 1 < s ∧ a r = true)
  | .earlierDigit r => a r

/-- A specific digit request must precede the current record. -/
def SlabLiteralRead.Earlier {L : ℕ} (s : ℕ) : SlabLiteralRead L → Prop
  | .earlierDigit r => r.val + 1 < s
  | _ => True

/-- The sign and magnitude of the variable center read the earlier table prefix. -/
def slabPrefixLiteralRead {d L : ℕ} (b s : ℕ) (i : Fin d) : ℕ → SlabLiteralRead L
  | 0 => .prefixNonzero
  | j + 1 =>
    let shift := b * (slabShiftBudget d L - d * L)
    if shift ≤ j then (targetPrefixAddress b i s (j - shift)).elim (.immediate false) .earlierDigit
    else .immediate false

private theorem slabPrefixLiteralRead_earlier {d L : ℕ} (b s : ℕ) (i : Fin d) (bit : ℕ) :
    SlabLiteralRead.Earlier s (slabPrefixLiteralRead (L := L) b s i bit) := by
  cases bit with
  | zero => trivial
  | succ j =>
    unfold slabPrefixLiteralRead
    dsimp only
    split
    · cases h : targetPrefixAddress b i s (j - b * (slabShiftBudget d L - d * L)) with
      | none => trivial
      | some r => exact targetPrefixAddress_before b i s _ r h
    · trivial

private theorem slabPrefixLiteralRead_value {d L : ℕ} (b s : ℕ) (i : Fin d) (a : Fin L → Bool)
    (hB : 0 < b) (bit : ℕ) :
    (slabPrefixLiteralRead b s i bit).value s a =
      signedCoefficientBit (-(slabClearedCenter b i s a : ℤ)) bit := by
  cases bit with
  | zero =>
    simp only [slabPrefixLiteralRead, SlabLiteralRead.value, signedCoefficientBit,
      neg_lt_zero, Int.natCast_pos, slabClearedCenter_pos_iff]
  | succ j =>
    let shift := b * (slabShiftBudget d L - d * L)
    change (if shift ≤ j then (targetPrefixAddress b i s (j - shift)).elim
      (SlabLiteralRead.immediate false) SlabLiteralRead.earlierDigit else SlabLiteralRead.immediate
        false).value s a = _
    simp only [signedCoefficientBit, Int.natAbs_neg, Int.natAbs_natCast, slabClearedCenter_bit hB]
    by_cases h : shift ≤ j
    · simp only [shift, h, ite_true, decide_true, Bool.true_and]
      cases targetPrefixAddress b i s (j - shift) <;> rfl
    · simp [shift, h, SlabLiteralRead.value]

variable {ι : Type*} [Fintype ι] {d L : ℕ} (p : TargetRationalProgram ι)

local notation "K" => Fintype.card (TargetSlabWires (d := d) p)

end Sandwich

