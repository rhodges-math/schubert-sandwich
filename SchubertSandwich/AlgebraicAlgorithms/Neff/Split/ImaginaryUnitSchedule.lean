import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionMulRecord
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionDirectory

/-! # Both signed vertices use the exact rational center, radius and slope -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- The imaginary unit record has numerator ±1 in the imaginary word. -/
def imaginaryUnitFractionBit (q : ℕ) (upper : Bool) (wire : ℕ) : Bool :=
  let n := 2 ^ q
  if wire < n then false
  else if wire < 2 * n then if upper then decide (wire = n) else true
  else decide (wire = 2 * n)

private theorem imaginaryUnitFractionBit_eq {q : ℕ} (upper : Bool) (i : Fin (F q)) :
    imaginaryUnitFractionBit q upper i.val =
      gaussianFractionRecordBits (GaussianFraction.ofInt 0 (if upper then 1 else -1)) i := by
  obtain ⟨row, bit, h⟩ := exists_block_address i
  have he : i = ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ := Fin.ext h
  rw [he, gaussianFractionRecordBits_at]
  change imaginaryUnitFractionBit q upper (row.val * 2 ^ q + bit.val) = _
  let n := 2 ^ q
  have hb := bit.isLt
  have hn := Nat.two_pow_pos q
  fin_cases row
  · change imaginaryUnitFractionBit q upper (0 * n + bit.val) = modularBit (↑(0 : ℤ) : Word q) bit
    rw [zero_mul, zero_add, imaginaryUnitFractionBit, ite_eq_left hb, Int.cast_zero]
    simp [modularBit]
  · change imaginaryUnitFractionBit q upper (1 * n + bit.val) =
      modularBit (↑(if upper then 1 else -1 : ℤ) : Word q) bit
    rw [one_mul, imaginaryUnitFractionBit, ite_eq_right (by omega : ¬ n + bit.val < n),
      ite_eq_left (by omega : n + bit.val < 2 * n)]
    cases upper
    · change true = modularBit (↑(-1 : ℤ) : Word q) bit
      have eq := modularBit_complement (0 : Word q) bit
      change modularBit (-(0 : Word q) - 1) bit = _ at eq
      rw [Int.cast_neg, Int.cast_one]
      simpa only [neg_zero, zero_sub, modularBit, ZMod.val_zero, Nat.zero_testBit, Bool.not_false]
        using eq.symm
    · change decide (n + bit.val = n) = modularBit (↑(1 : ℤ) : Word q) bit
      rw [Int.cast_one, modularBit_one]
      exact decide_eq_decide.mpr (by omega)
  · change imaginaryUnitFractionBit q upper (2 * n + bit.val) = modularBit (↑(1 : ℤ) : Word q) bit
    rw [imaginaryUnitFractionBit, ite_eq_right (by omega : ¬ 2 * n + bit.val < n),
      ite_eq_right (by omega : ¬ 2 * n + bit.val < 2*n), Int.cast_one, modularBit_one]
    exact decide_eq_decide.mpr (by omega)

/-- Apply the chosen imaginary unit to one given fraction. -/
def imaginaryUnitRoute (q : ℕ) (upper : Bool) (wire : ℕ) : AddressedGate :=
  if wire < F q then .constant (imaginaryUnitFractionBit q upper wire) else .copy (wire - F q)

/-- This multiplication leaves the common denominator intact. -/
abbrev imaginaryUnitFractionSchedule (q : ℕ) (upper : Bool) : LayerSchedule :=
  (bitSource (F q)).routeInto (gaussianFractionSchedule q .mul) (imaginaryUnitRoute q upper)

/-- The fraction equals ±i times the given input, with both integer coordinates exact. -/
theorem imaginaryUnitFractionSchedule_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) (upper : Bool)
    (x : GaussianFraction) (i : Fin (F q)) :
    (imaginaryUnitFractionSchedule q upper).circuit.eval (gaussianFractionRecordBits x) i =
      gaussianFractionRecordBits ((GaussianFraction.ofInt 0 (if upper then 1 else -1)).mul
        x) i := by
  let A := bitSource (F q)
  let M := gaussianFractionSchedule q .mul
  let t := GaussianFraction.ofInt 0 (if upper then 1 else -1)
  let input := gaussianFractionRecordBits (q := q) x
  have load : (fun j : Fin M.literalCount =>
      (imaginaryUnitRoute q upper j.val).eval (A.contents input 0)) =
      binaryBitInputs (gaussianFractionLiteralCount q .mul) (gaussianFractionRecordBits t)
        input := by
    funext j
    simp only [imaginaryUnitRoute, binaryBitInputs, carryInputs, Fin.val_cast]
    by_cases h : j.val < F q
    · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
      exact imaginaryUnitFractionBit_eq upper ⟨j.val,h⟩
    · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
      have hJ : j.val < 2 * F q := (j.cast (gaussianFractionLiteralCount q .mul)).isLt
      have hk : j.val - F q < F q := by omega
      exact bitSource_contents input ⟨j.val - F q, hk⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change M.contents _ M.depth i.val = _
  rw [load, ← M.eval_eq_contents]
  exact gaussianFractionRecord_eval hq .mul t x (fun h => by cases h) i

/-- The signed unit is written by comparing an address against the two field boundaries. -/
theorem imaginaryUnitFractionDirectory {q : List Bool → ℕ} (hq : UnaryFn q) (upper : Bool) :
    LayerDirectory (fun x => imaginaryUnitFractionSchedule (q x) upper) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let f := (c 3).mul n
  apply (LayerDirectory.source f).routeInto (gaussianFractionDirectory hq .mul)
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let m := f.comp hs
  let d := (c 2).mul w
  have field : DirectoryGate (fun x => AddressedGate.constant (imaginaryUnitFractionBit (q
    (shape x)) upper (wire x))) := by
    cases upper
    · let V := DirectoryGate.branch (hw.lt w) (DirectoryGate.constant false)
        (.branch (hw.lt d) (DirectoryGate.constant true) (.test (hw.eq d)))
      apply V.equal
      intro x
      by_cases h1 : wire x < 2 ^ q (shape x) <;> by_cases h2 : wire x < 2 * 2 ^ q (shape x) <;>
        simp [imaginaryUnitFractionBit, h1, h2]
    · let V := DirectoryGate.branch (hw.lt w) (DirectoryGate.constant false)
        (.branch (hw.lt d) (.test (hw.eq w)) (.test (hw.eq d)))
      apply V.equal
      intro x
      by_cases h1 : wire x < 2 ^ q (shape x) <;> by_cases h2 : wire x < 2 * 2 ^ q (shape x) <;>
        simp [imaginaryUnitFractionBit, h1, h2]
  exact .branch (hw.lt m) field (.copy (hw.sub m))

end RelativizedClasses