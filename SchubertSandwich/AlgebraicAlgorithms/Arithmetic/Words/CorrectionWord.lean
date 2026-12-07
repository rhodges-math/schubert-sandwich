import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.CorrectionFlags
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerLayout
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.IntegerDivision

/-! # From two comparison bits to exact correction of the quotient -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private def correctionOffset (negative nonnegative : Bool) : ℤ :=
  if negative then -1 else if nonnegative then 1 else 0

private theorem modularBit_correctionOffset {q : ℕ} (negative nonnegative : Bool) (i : Fin
    (2 ^ q)) :
    modularBit (correctionOffset negative nonnegative : Word q) i =
      if i.val = 0 then negative || nonnegative else negative := by
  have hzero : modularBit (0 : Word q) i = false := by simp [modularBit]
  have hneg : modularBit (-1 : Word q) i = true := by
    have h : modularBit (-(0 : Word q) - 1) i = !(modularBit (0 : Word q) i) :=
      modularBit_complement 0 i
    simpa only [neg_zero, zero_sub, hzero, Bool.not_false] using h
  cases negative <;> cases nonnegative <;> by_cases hi : i.val = 0 <;>
    simp [correctionOffset, hi, hzero, modularBit_one, hneg]

private def correctionAdditionGate (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  if wire < n then .copy wire
  else if wire = n then .disj n (n + 1)
  else .copy n

/-- Add the selected offset to the guess. The two signs determine whether
the offset is a word of all ones, the word for one, or zero. -/
abbrev correctionSchedule (q : ℕ) : LayerSchedule :=
  (correctionFlagsFrame q).routeInto (carryAdderSchedule q) (correctionAdditionGate q)

private theorem correctionAdditionGate_eval {q : ℕ} (g : Word q) (neg₁ pos₂ : Bool)
    (read : ℕ → Bool)
    (hread : ∀ j : Fin (2 ^ q + 2), read j.val = correctionFlagsInputs g neg₁ pos₂ j)
    (i : Fin (2 * 2 ^ q)) :
    (correctionAdditionGate q i.val).eval read =
      carryInputs (modularBit g) (modularBit (correctionOffset neg₁ pos₂ : Word q)) i := by
  let n := 2 ^ q
  have npos : 0 < n := Nat.two_pow_pos _
  have hi : i.val < 2 * n := i.isLt
  have hn : read n = neg₁ := by
    rw [hread ⟨n, by omega⟩, correctionFlagsInputs]
    simp [n]
  have hn' : read (n + 1) = pos₂ := by
    rw [hread ⟨n + 1, by omega⟩, correctionFlagsInputs]
    simp [n]
  by_cases hlo : i.val < n
  · rw [correctionAdditionGate, ite_eq_left hlo, AddressedGate.eval,
      hread ⟨i.val, by omega⟩, correctionFlagsInputs, carryInputs,
      dite_eq_left (show i.val < 2 ^ q from hlo), dite_eq_left (show i.val < 2 ^ q from hlo)]
  · rw [correctionAdditionGate, ite_eq_right hlo, carryInputs,
      dite_eq_right (show ¬i.val < 2 ^ q from hlo), modularBit_correctionOffset]
    by_cases he : i.val = n
    · rw [ite_eq_left he, AddressedGate.eval, hn, hn']
      simp only [he, n, Nat.sub_self, ite_true]
    · rw [ite_eq_right he, AddressedGate.eval, hn]
      have h : i.val - n ≠ 0 := by omega
      rw [ite_eq_right h]

/-- The adjusted signed word is exact whenever the two differences fit. -/
theorem correctionSchedule_eval {q : ℕ} (g a b : ℤ)
    (h₁ : signedWordFits (2 ^ q) (a - g * b))
    (h₂ : signedWordFits (2 ^ q) (a - (g + 1) * b)) (i : Fin (2 ^ q)) :
    (correctionSchedule q).circuit.eval (correctionInputs (g : Word q) (a : Word q)
      (b : Word q)) i =
      modularBit (correctGeometricQuotient a b g : Word q) i := by
  let neg₁ := decide (a < g * b)
  let pos₂ := decide ((g + 1) * b ≤ a)
  let S := correctionFlagsFrame q
  let A := carryAdderSchedule q
  let args := correctionInputs (g : Word q) (a : Word q) (b : Word q)
  let read := S.contents args S.depth
  have hread (j : Fin (2 ^ q + 2)) : read j.val = correctionFlagsInputs (g : Word q) neg₁ pos₂ j :=
    correctionFlagsFrame_contents g a b h₁ h₂ j
  have hr : (fun j : Fin A.literalCount => (correctionAdditionGate q j.val).eval read) =
    carryInputs (modularBit (g : Word q)) (modularBit (correctionOffset neg₁ pos₂ : Word q)) :=
    funext (correctionAdditionGate_eval (g : Word q) neg₁ pos₂ read hread)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change A.contents (fun j => (correctionAdditionGate q j.val).eval read) A.depth i.val = _
  rw [hr, ← A.eval_eq_contents _ i, carryAdder_modularBit, ← Int.cast_add]
  congr 2
  dsimp only [neg₁, pos₂, correctionOffset, correctGeometricQuotient]
  by_cases hn : a < g * b <;> by_cases hp : (g + 1) * b ≤ a <;> simp [hn, hp, sub_eq_add_neg]

end RelativizedClasses
