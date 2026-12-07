import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Subtract
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.CircuitCorrect
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.CarriedRegisters

/-! # Product and differences for the correction comparisons -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Pack the guessed quotient, the dividend, and the divisor consecutively. -/
def correctionInputs {q : ℕ} (guess dividend divisor : Word q) (i : Fin (3 * 2 ^ q)) : Bool :=
  if h : i.val < 2 ^ q then modularBit guess ⟨i.val, h⟩
  else carryInputs (modularBit dividend) (modularBit divisor) ⟨i.val - 2 ^ q, by omega⟩

private theorem correctionInputs_head {q : ℕ} (g a b : Word q) (i : Fin (2 ^ q)) :
    correctionInputs g a b ⟨i.val, by have h := i.isLt; omega⟩ = modularBit g i := by
  unfold correctionInputs
  rw [dite_eq_left i.isLt]

private theorem correctionInputs_tail {q : ℕ} (g a b : Word q) (i : Fin (2 * 2 ^ q)) :
    correctionInputs g a b ⟨2 ^ q + i.val, by have h := i.isLt; omega⟩ =
      carryInputs (modularBit a) (modularBit b) i := by
  have hskip : ¬ 2 ^ q + i.val < 2 ^ q := by omega
  unfold correctionInputs
  rw [dite_eq_right hskip]
  congr 1
  apply Fin.ext
  exact Nat.add_sub_cancel_left _ _

private def correctionProductGate (q wire : ℕ) : AddressedGate :=
  .copy (if wire < 2 ^ q then wire else 2 ^ q + wire)

private abbrev correctionProductFrame (q : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let T := productSchedule q
  (bitSource (3 * n)).routeInto (T.carryAlong (3 * n))
    (T.carryRoute (correctionProductGate q) AddressedGate.copy)

private theorem correctionProductFrame_contents {q : ℕ} (guess a b : Word q) :
    let S := correctionProductFrame q
    let T := productSchedule q
    let args := correctionInputs guess a b
    (∀ i : Fin (2 ^ q), S.contents args S.depth i.val = modularBit (guess * b) i) ∧
      ∀ i : Fin (3 * 2 ^ q), S.contents args S.depth (T.width + i.val) = args i := by
  let n := 2 ^ q
  let S := correctionProductFrame q
  let T := productSchedule q
  let B := bitSource (3 * n)
  let args := correctionInputs guess a b
  have hread (i : Fin (3 * n)) : B.contents args B.depth i.val = args i := by
    change (if h : i.val < 3 * n then args ⟨i.val, h⟩ else false) = _
    rw [dite_eq_left i.isLt]
  have hc : (fun i : Fin T.literalCount => (correctionProductGate q i.val).eval
      (B.contents args B.depth)) = carryInputs (modularBit guess) (modularBit b) := by
    funext i
    have hi : i.val < 2 * n := i.isLt
    by_cases hlo : i.val < n
    · rw [correctionProductGate, ite_eq_left hlo, AddressedGate.eval, hread ⟨i.val, by omega⟩]
      rw [show args ⟨i.val, by omega⟩ = modularBit guess ⟨i.val, hlo⟩ from
        correctionInputs_head guess a b ⟨i.val, hlo⟩, carryInputs, dite_eq_left hlo]
    · rw [correctionProductGate, ite_eq_right hlo, AddressedGate.eval, hread ⟨n + i.val, by omega⟩]
      rw [show args ⟨n + i.val, by omega⟩ = carryInputs (modularBit a) (modularBit b) i from
        correctionInputs_tail guess a b i]
      simp only [carryInputs, dite_eq_right (show ¬ i.val < 2 ^ q from hlo)]
  have h := B.routeCarryAlong_contents T (3 * n) (correctionProductGate q) AddressedGate.copy args
  have hhold : (fun i : Fin (3 * n) => (AddressedGate.copy i.val).eval (B.contents args B.depth)) =
      args := funext hread
  rw [hc, hhold] at h
  change (∀ i : Fin n, S.contents args S.depth i.val = _) ∧ _
  rw [h]
  constructor
  · intro i
    rw [T.carryAlong_core _ _ (i.isLt.trans_le T.resultCount_le), ← T.eval_eq_contents _ i]
    exact productSchedule_eval _ _ i
  · intro i
    exact T.carryAlong_retained _ _ le_rfl i

private def firstDifferenceGate (q wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then .copy ((productSchedule q).width + (2 ^ q + wire))
  else .copy (wire - 2 ^ q)

private def firstDifferenceRetainGate (q wire : ℕ) : AddressedGate :=
  .copy ((productSchedule q).width + (if wire < 2 ^ q then wire else 2 ^ q + wire))

/-- Compute the first comparison difference and retain the guess and divisor. -/
abbrev firstDifferenceFrame (q : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let T := wordSubtractSchedule q
  (correctionProductFrame q).routeInto (T.carryAlong (2 * n))
    (T.carryRoute (firstDifferenceGate q) (firstDifferenceRetainGate q))

/-- The first comparison difference and the two retained words. -/
theorem firstDifferenceFrame_contents {q : ℕ} (guess a b : Word q) :
    let S := firstDifferenceFrame q
    let T := wordSubtractSchedule q
    let args := correctionInputs guess a b
    (∀ i : Fin (2 ^ q), S.contents args S.depth i.val = modularBit (a - guess * b) i) ∧
    ∀ i : Fin (2 * 2 ^ q), S.contents args S.depth (T.width + i.val) =
      carryInputs (modularBit guess) (modularBit b) i := by
  let n := 2 ^ q
  let T := wordSubtractSchedule q
  let B := correctionProductFrame q
  let S := firstDifferenceFrame q
  let args := correctionInputs guess a b
  obtain ⟨hproduct, hret⟩ := correctionProductFrame_contents guess a b
  have hc : (fun i : Fin T.literalCount => (firstDifferenceGate q i.val).eval
      (B.contents args B.depth)) = carryInputs (modularBit a) (modularBit (guess * b)) := by
    funext i
    have hi : i.val < 2 * n := i.isLt
    by_cases hlo : i.val < n
    · rw [firstDifferenceGate, ite_eq_left hlo, AddressedGate.eval, hret ⟨n + i.val, by omega⟩]
      rw [correctionInputs_tail guess a b i, carryInputs, carryInputs, dite_eq_left hlo,
        dite_eq_left hlo]
    · rw [firstDifferenceGate, ite_eq_right hlo, AddressedGate.eval, hproduct ⟨i.val - n, by omega⟩]
      simp only [carryInputs, dite_eq_right (show ¬i.val < 2 ^ q from hlo)]
      rfl
  have hr : (fun i : Fin (2 * n) => (firstDifferenceRetainGate q i.val).eval
      (B.contents args B.depth)) = carryInputs (modularBit guess) (modularBit b) := by
    funext i
    have hi := i.isLt
    by_cases hlo : i.val < n
    · rw [firstDifferenceRetainGate, ite_eq_left hlo, AddressedGate.eval, hret ⟨i.val, by omega⟩]
      rw [correctionInputs_head guess a b ⟨i.val, hlo⟩, carryInputs, dite_eq_left hlo]
    · rw [firstDifferenceRetainGate, ite_eq_right hlo, AddressedGate.eval, hret ⟨n + i.val,
      by omega⟩]
      rw [correctionInputs_tail guess a b i, carryInputs, carryInputs, dite_eq_right hlo,
        dite_eq_right hlo]
  have h := B.routeCarryAlong_contents T (2 * n) (firstDifferenceGate q) (firstDifferenceRetainGate
    q) args
  rw [hc, hr] at h
  change (∀ i : Fin n, S.contents args S.depth i.val = _) ∧ _
  rw [h]
  constructor
  · intro i
    rw [T.carryAlong_core _ _ (i.isLt.trans_le T.resultCount_le), ← T.eval_eq_contents _ i]
    exact wordSubtractSchedule_eval _ _ i
  · intro i
    exact T.carryAlong_retained _ _ le_rfl i

open Complexity

private theorem correctionProductDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => correctionProductFrame (q x)) := by
  let n := DirectoryNat.twoPow hq
  let slots := (DirectoryNat.constant 3).mul n
  apply (LayerDirectory.source slots).routeCarryAlong (productDirectory hq) slots
  · intro shape layer wire hs _ hw
    let w := n.comp hs
    exact .copy (DirectoryNat.branch (hw.lt w) hw (w.add hw))
  · intro shape layer wire hs _ hw
    exact .copy hw

/-- The first difference frame has a directory determined by the unary word exponent. -/
theorem firstDifferenceDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => firstDifferenceFrame (q x)) := by
  let n := DirectoryNat.twoPow hq
  let P := productDirectory hq
  apply (correctionProductDirectory hq).routeCarryAlong
    (PolynomialSystems.Berkowitz.wordSubtractDirectory hq)
    ((DirectoryNat.constant 2).mul n)
  · intro shape layer wire hs _ hw
    let w := n.comp hs
    let width := P.width.comp hs
    exact .branch (hw.lt w) (.copy (width.add (w.add hw))) (.copy (hw.sub w))
  · intro shape layer wire hs _ hw
    let w := n.comp hs
    let width := P.width.comp hs
    exact .copy (width.add (DirectoryNat.branch (hw.lt w) hw (w.add hw)))

end RelativizedClasses
