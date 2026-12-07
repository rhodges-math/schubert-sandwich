import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionMulRecord
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairReadout
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.PackedTwoRecords

/-! # The exact complex displacement between two fraction endpoints -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- Multiplying by the constant fraction −1 negates both numerator fields exactly. -/
private theorem fraction_mul_neg_one (x : GaussianFraction) :
    x.mul (GaussianFraction.ofInt (-1) 0) = x.neg := by
  cases x
  simp [GaussianFraction.mul, GaussianFraction.ofInt, GaussianFraction.neg]

/-- Every real word bit is one, the imaginary word vanishes, and the denominator is one. -/
def negativeUnitFractionBit (q wire : ℕ) : Bool :=
  decide (wire < 2 ^ q ∨ wire = 2 * 2 ^ q)

private theorem negativeUnitFractionBit_eq {q : ℕ} (i : Fin (F q)) :
    negativeUnitFractionBit q i.val = gaussianFractionRecordBits (GaussianFraction.ofInt
      (-1) 0) i := by
  obtain ⟨row, bit, e⟩ := exists_block_address i
  rw [show i = ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ from Fin.ext e,
    gaussianFractionRecordBits_at]
  have hbit := bit.isLt
  have hn := Nat.two_pow_pos q
  fin_cases row
  · change decide (0 * 2 ^ q + bit.val < 2 ^ q ∨ 0 * 2 ^ q + bit.val = 2 * 2 ^ q) =
      modularBit (↑(-1 : ℤ) : Word q) bit
    rw [zero_mul, zero_add, decide_eq_true (Or.inl hbit), Int.cast_neg, Int.cast_one]
    have hf := modularBit_complement (0 : Word q) bit
    change modularBit (-(0 : Word q) - 1) bit = _ at hf
    simpa only [neg_zero, zero_sub, modularBit, ZMod.val_zero, Nat.zero_testBit, Bool.not_false]
      using hf.symm
  · change decide (1 * 2 ^ q + bit.val < 2 ^ q ∨ 1 * 2 ^ q + bit.val = 2 * 2 ^ q) =
      modularBit (↑(0 : ℤ) : Word q) bit
    rw [one_mul, decide_eq_false (by omega)]
    simp [modularBit]
  · change decide (2 * 2 ^ q + bit.val < 2 ^ q ∨ 2 * 2 ^ q + bit.val = 2 * 2 ^ q) =
      modularBit (↑(1 : ℤ) : Word q) bit
    rw [Int.cast_one, modularBit_one]
    exact decide_eq_decide.mpr (by omega)

/-- The source first provides the endpoint; the second operand is the fixed negative unit. -/
def fractionNegationRoute (q wire : ℕ) : AddressedGate :=
  if wire < F q then .copy wire else .constant (negativeUnitFractionBit q (wire - F q))

/-- Negate a fraction through the checked Gaussian product. -/
abbrev gaussianFractionNegationSchedule (q : ℕ) : LayerSchedule :=
  (bitSource (F q)).routeInto (gaussianFractionSchedule q .mul) (fractionNegationRoute q)

/-- The field numerator bits are exact and the original denominator is retained. -/
theorem gaussianFractionNegationSchedule_eval {q : ℕ} (hq : 3 ≤ 2 ^ q)
    (x : GaussianFraction) (i : Fin (F q)) :
    (gaussianFractionNegationSchedule q).circuit.eval (gaussianFractionRecordBits x) i =
      gaussianFractionRecordBits x.neg i := by
  let A := bitSource (F q)
  let B := gaussianFractionSchedule q .mul
  let left := gaussianFractionRecordBits (q := q) x
  let y := GaussianFraction.ofInt (-1) 0
  let right := gaussianFractionRecordBits (q := q) y
  have packed : (fun j : Fin B.literalCount => (fractionNegationRoute q j.val).eval
      (A.contents left 0)) = binaryBitInputs (gaussianFractionLiteralCount q .mul) left right := by
    funext j
    simp only [fractionNegationRoute, binaryBitInputs, carryInputs, Fin.val_cast]
    by_cases h : j.val < F q
    · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
      exact bitSource_contents left ⟨j.val, h⟩
    · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
      exact negativeUnitFractionBit_eq ⟨j.val - F q, by
        have hj : j.val < 2 * F q := (j.cast (gaussianFractionLiteralCount q .mul)).isLt; omega⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, packed,
    ← B.eval_eq_contents]
  exact (gaussianFractionRecord_eval hq .mul x y (fun h => by cases h) i).trans
    (congrArg (fun t => gaussianFractionRecordBits t i) (fraction_mul_neg_one x))

/-- The first half is copied and both nonzero constant fields are decided by their address. -/
theorem gaussianFractionNegationDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => gaussianFractionNegationSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let f := (c 3).mul n
  apply (LayerDirectory.source f).routeInto (gaussianFractionDirectory hq .mul)
  intro shape layer wire hs _ hw
  let m := f.comp hs
  let w := n.comp hs
  let j := hw.sub m
  exact .branch (hw.lt m) (.copy hw) (.test ((j.lt w).or (j.eq ((c 2).mul w))))

/-- From [left,right], place the right endpoint first and the negated left one second. -/
abbrev contourDisplacementFrame (q : ℕ) : LayerSchedule :=
  let A := bitSource (2 * F q)
  let R := A.routeInto (bitSource (F q)) (fun i => .copy (F q + i))
  let L := A.routeInto (gaussianFractionNegationSchedule q) AddressedGate.copy
  R.parallelPair L

/-- The displacement is the right endpoint plus the exact negation of the left. -/
abbrev contourDisplacementSchedule (q : ℕ) : LayerSchedule :=
  (contourDisplacementFrame q).routeInto (gaussianFractionSchedule q .add) AddressedGate.copy

private theorem contourDisplacementFrame_load {q : ℕ} (hq : 3 ≤ 2 ^ q)
    (x y : GaussianFraction) :
    let S := contourDisplacementFrame q
    let input := carryInputs (gaussianFractionRecordBits x) (gaussianFractionRecordBits y)
    (fun i : Fin (2 * F q) => S.contents input S.depth i.val) =
      carryInputs (gaussianFractionRecordBits y) (gaussianFractionRecordBits x.neg) := by
  intro S input
  let A := bitSource (2 * F q)
  let B := gaussianFractionNegationSchedule q
  let R := A.routeInto (bitSource (F q)) (fun i => .copy (F q + i))
  let L := A.routeInto B AddressedGate.copy
  let X := gaussianFractionRecordBits (q := q) x
  let Y := gaussianFractionRecordBits (q := q) y
  have load : (fun i : Fin B.literalCount => (AddressedGate.copy i.val).eval (A.contents
    input 0)) = X :=
    funext (bitSource_carryInputs_first X Y)
  apply LayerSchedule.parallelPair_load (A := R) (B := L) rfl rfl input
  · intro i
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
      AddressedGate.eval]
    exact bitSource_carryInputs_second X Y i
  · intro i
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
    have hInput : input ∘ Fin.cast (show R.literalCount = L.literalCount from rfl) = input :=
      funext (fun k => congrArg input (Fin.ext rfl))
    simp only [hInput] at *
    rw [load, ← B.eval_eq_contents]
    exact gaussianFractionNegationSchedule_eval hq x i

/-- All bits form the unreduced contour displacement used by the finite integral. -/
theorem contourDisplacementSchedule_eval {q : ℕ} (hq : 3 ≤ 2 ^ q)
    (x y : GaussianFraction) (i : Fin (F q)) :
    (contourDisplacementSchedule q).circuit.eval
      (carryInputs (gaussianFractionRecordBits x) (gaussianFractionRecordBits y)) i =
      gaussianFractionRecordBits (y.add x.neg) i := by
  let B := gaussianFractionSchedule q .add
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change B.contents _ B.depth i.val = _
  have load := contourDisplacementFrame_load hq x y
  have pack : (fun j : Fin B.literalCount => (AddressedGate.copy j.val).eval
    ((contourDisplacementFrame q).contents
      (carryInputs (gaussianFractionRecordBits x) (gaussianFractionRecordBits y))
      (contourDisplacementFrame q).depth)) =
      binaryBitInputs (gaussianFractionLiteralCount q .add) (gaussianFractionRecordBits y)
        (gaussianFractionRecordBits x.neg) :=
    funext (fun j => congrFun load (j.cast (gaussianFractionLiteralCount q .add)))
  rw [pack, ← B.eval_eq_contents]
  exact gaussianFractionRecord_eval hq .add y x.neg (fun h => by cases h) i

/-- Every displacement instruction is an address test or one from the Gaussian arithmetic. -/
theorem contourDisplacementDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => contourDisplacementSchedule (q x)) := by
  let c := DirectoryNat.constant
  let f := (c 3).mul (DirectoryNat.twoPow hq)
  let A := LayerDirectory.source ((c 2).mul f)
  let R := A.routeInto (LayerDirectory.source f) (route := fun x i => .copy (F (q x) + i))
    (fun {_shape _layer _wire} hs _ hw => DirectoryGate.copy ((f.comp hs).add hw))
  let L := A.routeInto (gaussianFractionNegationDirectory hq) (route := fun _ => AddressedGate.copy)
    (fun {_shape _layer _wire} _ _ hw => DirectoryGate.copy hw)
  exact (R.parallelPair L).routeInto (gaussianFractionDirectory hq .add) (fun {_shape _layer _wire}
    _ _ hw => .copy hw)

end RelativizedClasses