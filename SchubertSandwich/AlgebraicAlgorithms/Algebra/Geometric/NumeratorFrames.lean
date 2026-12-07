import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DivisionPowerDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Subtract
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.WordSum
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.CarriedRegisters
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.IntegerDivision

/-! # Exact modular evaluation of the geometric numerator -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Natural constants are read at their named bit address. -/
theorem modularBit_natCast {W : ℕ} (value : ℕ) (i : Fin W) :
    modularBit (value : ZMod (2 ^ W)) i = value.testBit i.val := by
  let _ : NeZero (2 ^ W : ℕ) := ⟨by positivity⟩
  simp only [modularBit, ZMod.val_natCast, Nat.testBit_mod_two_pow, i.isLt, decide_true,
    Bool.true_and]

private def baseOperandGate (q scale wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then .constant ((2 ^ scale : ℕ).testBit wire) else .copy wire

private abbrev divisionBaseFrame (q scale : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let T := wordSubtractSchedule q
  (bitSource (2 * n)).routeInto (T.carryAlong (2 * n))
    (T.carryRoute (baseOperandGate q scale) AddressedGate.copy)

private theorem baseOperandGate_eval {q : ℕ} (scale : ℕ) (a b : Word q) (i : Fin (2 * 2 ^ q)) :
    (baseOperandGate q scale i.val).eval
       ((bitSource (2 * 2 ^ q)).contents (carryInputs (modularBit a) (modularBit b)) 0) =
        carryInputs (modularBit ((2 : Word q) ^ scale)) (modularBit b) i := by
  by_cases hi : i.val < 2 ^ q
  · simp only [baseOperandGate, ite_eq_left hi, AddressedGate.eval, carryInputs, dite_eq_left hi]
    exact (modularBit_natCast (2 ^ scale) ⟨i.val, hi⟩).symm.trans (by simp)
  · simp only [baseOperandGate, ite_eq_right hi, AddressedGate.eval, LayerSchedule.contents,
      dite_eq_left i.isLt, carryInputs, dite_eq_right hi]

private theorem divisionBaseFrame_contents {q : ℕ} (scale : ℕ) (a b : Word q) :
    let S := divisionBaseFrame q scale
    let T := wordSubtractSchedule q
    let args := carryInputs (modularBit a) (modularBit b)
    (∀ i : Fin (2 ^ q), S.contents args S.depth i.val = modularBit ((2 : Word q) ^ scale - b) i) ∧
      ∀ i : Fin (2 * 2 ^ q), S.contents args S.depth (T.width + i.val) = args i := by
  let T := wordSubtractSchedule q
  let args := carryInputs (modularBit a) (modularBit b)
  let S := divisionBaseFrame q scale
  have hbase := (bitSource (2 * 2 ^ q)).routeCarryAlong_contents T (2 * 2 ^ q)
    (baseOperandGate q scale) AddressedGate.copy args
  have hx : (fun i : Fin T.literalCount => (baseOperandGate q scale i.val).eval
       ((bitSource (2 * 2 ^ q)).contents args 0)) =
       carryInputs (modularBit ((2 : Word q) ^ scale)) (modularBit b) :=
    funext (baseOperandGate_eval scale a b)
  have hcarry : (fun i : Fin (2 * 2 ^ q) => (AddressedGate.copy i.val).eval
       ((bitSource (2 * 2 ^ q)).contents args 0)) = args := by
    funext i
    simp only [AddressedGate.eval, LayerSchedule.contents, dite_eq_left i.isLt]
  rw [hx, hcarry] at hbase
  change (∀ i : Fin (2 ^ q), S.contents args S.depth i.val = _) ∧ _
  rw [hbase]
  constructor
  · intro i
    rw [T.carryAlong_core _ _ (i.isLt.trans_le T.resultCount_le), ← T.eval_eq_contents _ i]
    exact wordSubtractSchedule_eval _ _ i
  · intro i
    exact T.carryAlong_retained _ _ le_rfl i

private abbrev divisionSeriesFrame (q scale terms : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let T := geometricWordSumSchedule q scale terms
  (divisionBaseFrame q scale).routeInto (T.carryAlong (2 * n))
    (T.carryRoute AddressedGate.copy
      (fun i => .copy ((wordSubtractSchedule q).width + i)))

private theorem divisionSeriesFrame_contents {q scale terms : ℕ} (ht : terms ≤ 2 ^ q)
    (a b : Word q) :
    let S := divisionSeriesFrame q scale terms
    let T := geometricWordSumSchedule q scale terms
    let x := (2 : Word q) ^ scale - b
    let args := carryInputs (modularBit a) (modularBit b)
    (∀ i : Fin (2 ^ q), S.contents args S.depth i.val =
        modularBit (∑ j ∈ Finset.range terms, x ^ j * 2 ^ (scale * (terms - 1 - j))) i) ∧
      ∀ i : Fin (2 * 2 ^ q), S.contents args S.depth (T.width + i.val) = args i := by
  let T := geometricWordSumSchedule q scale terms
  let S := divisionSeriesFrame q scale terms
  let B := divisionBaseFrame q scale
  let args := carryInputs (modularBit a) (modularBit b)
  let x := (2 : Word q) ^ scale - b
  obtain ⟨hb, hret⟩ := divisionBaseFrame_contents scale a b
  have h := B.routeCarryAlong_contents T (2 * 2 ^ q)
    AddressedGate.copy (fun i => .copy ((wordSubtractSchedule q).width + i)) args
  have hb' : (fun i : Fin T.literalCount =>
    (AddressedGate.copy i.val).eval (B.contents args B.depth)) = modularBit x := funext hb
  have hret' : (fun i : Fin (2 * 2 ^ q) =>
    (AddressedGate.copy ((wordSubtractSchedule q).width + i.val)).eval
      (B.contents args B.depth)) = args := funext hret
  rw [hb', hret'] at h
  change (∀ i : Fin (2 ^ q), S.contents args S.depth i.val = _) ∧ _
  rw [h]
  constructor
  · intro i
    rw [T.carryAlong_core _ _ (i.isLt.trans_le T.resultCount_le), ← T.eval_eq_contents _ i]
    exact geometricWordSumSchedule_eval ht _ i
  · intro i
    exact T.carryAlong_retained _ _ le_rfl i

private def numeratorOperandGate (q scale terms wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then .copy ((geometricWordSumSchedule q scale terms).width + wire)
  else .copy (wire - 2 ^ q)

/-- Evaluate the numerator into the result prefix, retaining the original operands
at the end of the product workspace for the comparison steps. -/
abbrev divisionNumeratorFrame (q scale terms : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let T := productSchedule q
  (divisionSeriesFrame q scale terms).routeInto (T.carryAlong (2 * n))
    (T.carryRoute (numeratorOperandGate q scale terms)
      (fun i => .copy ((geometricWordSumSchedule q scale terms).width + i)))

/-- The numerator frame returns the cleared series and keeps the original operands. -/
theorem divisionNumeratorFrame_contents {q scale terms : ℕ} (ht : terms ≤ 2 ^ q) (a b : Word q) :
    let S := divisionNumeratorFrame q scale terms
    let x := (2 : Word q) ^ scale - b
    let args := carryInputs (modularBit a) (modularBit b)
    (∀ i : Fin (2 ^ q), S.contents args S.depth i.val =
        modularBit (a * ∑ j ∈ Finset.range terms, x ^ j * 2 ^ (scale * (terms - 1 - j))) i) ∧
      ∀ i : Fin (2 * 2 ^ q),
        S.contents args S.depth ((productSchedule q).width + i.val) = args i := by
  let T := productSchedule q
  let B := divisionSeriesFrame q scale terms
  let S := divisionNumeratorFrame q scale terms
  let U := geometricWordSumSchedule q scale terms
  let args := carryInputs (modularBit a) (modularBit b)
  let x := (2 : Word q) ^ scale - b
  let total := ∑ j ∈ Finset.range terms, x ^ j * 2 ^ (scale * (terms - 1 - j))
  obtain ⟨hb, hret⟩ := divisionSeriesFrame_contents ht a b
  have h := B.routeCarryAlong_contents T (2 * 2 ^ q) (numeratorOperandGate q scale terms)
    (fun i => .copy (U.width + i)) args
  have hc : (fun i : Fin T.literalCount =>
    (numeratorOperandGate q scale terms i.val).eval (B.contents args B.depth)) =
      carryInputs (modularBit a) (modularBit total) := by
    funext i
    by_cases hi : i.val < 2 ^ q
    · simp only [numeratorOperandGate, ite_eq_left hi, AddressedGate.eval]
      rw [show B.contents args B.depth (U.width + i.val) = args i from hret i]
      simp only [args, carryInputs, dite_eq_left hi]
    · simp only [numeratorOperandGate, ite_eq_right hi, AddressedGate.eval, carryInputs,
      dite_eq_right hi]
      exact hb ⟨i.val - 2 ^ q, by have := i.isLt; change i.val < 2 * 2 ^ q at this; omega⟩
  have hret' : (fun i : Fin (2 * 2 ^ q) =>
    (AddressedGate.copy (U.width + i.val)).eval (B.contents args B.depth)) = args := funext hret
  rw [hc, hret'] at h
  change (∀ i : Fin (2 ^ q), S.contents args S.depth i.val = _) ∧ _
  rw [h]
  constructor
  · intro i
    rw [T.carryAlong_core _ _ (i.isLt.trans_le T.resultCount_le), ← T.eval_eq_contents _ i]
    exact productSchedule_eval _ _ i
  · intro i
    exact T.carryAlong_retained _ _ le_rfl i

/-- Casting the signed numerator gives precisely the modular numerator. -/
theorem geometricQuotientNumerator_word {q : ℕ} (a b : ℤ) (scale terms : ℕ) :
    (geometricQuotientNumerator a b scale terms : Word q) =
      (a : Word q) * ∑ j ∈ Finset.range terms, ((2 : Word q) ^ scale - b) ^ j *
        2 ^ (scale * (terms - 1 - j)) := by
  unfold geometricQuotientNumerator
  push_cast [pow_mul]
  rfl

open Complexity

private theorem divisionBaseDirectory {q scale : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat scale) :
    LayerDirectory (fun x => divisionBaseFrame (q x) (scale x)) := by
  let n := DirectoryNat.twoPow hq
  let two := DirectoryNat.constant 2
  let both := two.mul n
  apply (LayerDirectory.source both).routeCarryAlong
    (PolynomialSystems.Berkowitz.wordSubtractDirectory hq) both
  · intro shape layer wire hf _ hw
    let w := n.comp hf
    have h := DirectoryGate.branch (hw.lt w) (.test (hw.eq (hs.comp hf))) (.copy hw)
    apply h.equal
    intro x
    change (if wire x < 2 ^ q (shape x) then AddressedGate.constant (decide (wire x = scale
      (shape x)))
      else AddressedGate.copy (wire x)) =
      (if wire x < 2 ^ q (shape x) then AddressedGate.constant ((2 ^ scale (shape x) : ℕ).testBit
        (wire x))
      else AddressedGate.copy (wire x))
    simp only [Nat.testBit_two_pow, eq_comm]
  · intro shape layer wire hf _ hw
    exact .copy hw

private theorem divisionSeriesDirectory {q scale terms : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat scale) (ht : DirectoryNat terms) :
    LayerDirectory (fun x => divisionSeriesFrame (q x) (scale x) (terms x)) := by
  let n := DirectoryNat.twoPow hq
  apply (divisionBaseDirectory hq hs).routeCarryAlong (geometricWordSumDirectory hq hs ht)
    ((DirectoryNat.constant 2).mul n)
  · intro shape layer wire hf _ hw
    exact .copy hw
  · intro shape layer wire hf _ hw
    exact .copy (((PolynomialSystems.Berkowitz.wordSubtractDirectory hq).width.comp hf).add hw)

/-- Construct a directory for the scaled division numerator from its word exponent, scale and term
count. -/
theorem divisionNumeratorDirectory {q scale terms : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat scale) (ht : DirectoryNat terms) :
    LayerDirectory (fun x => divisionNumeratorFrame (q x) (scale x) (terms x)) := by
  let n := DirectoryNat.twoPow hq
  let G := geometricWordSumDirectory hq hs ht
  apply (divisionSeriesDirectory hq hs ht).routeCarryAlong (productDirectory hq)
    ((DirectoryNat.constant 2).mul n)
  · intro shape layer wire hf _ hw
    let w := n.comp hf
    exact .branch (hw.lt w) (.copy ((G.width.comp hf).add hw)) (.copy (hw.sub w))
  · intro shape layer wire hf _ hw
    exact .copy ((G.width.comp hf).add hw)

end RelativizedClasses
