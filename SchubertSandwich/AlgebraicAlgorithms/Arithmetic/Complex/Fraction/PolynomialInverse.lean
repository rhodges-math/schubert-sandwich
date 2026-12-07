import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.PolynomialRecord
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionMulRecord
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionDirectory

/-! # Reciprocal of one polynomial coefficient with its common denominator -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev W (q : ℕ) := gaussianCoefficientCapacity q + 2 ^ q
private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- The unused second operand is the ordinary fraction 0/1. -/
def reciprocalRecordRoute (q wire : ℕ) : AddressedGate :=
  if wire < F q then .copy wire else .constant (decide (wire = F q + 2 * 2 ^ q))

/-- Scalar reciprocal on the selected coefficient, written as a constant polynomial. -/
abbrev polynomialCoefficientReciprocalSchedule (q coefficient : ℕ) : LayerSchedule :=
  ((polynomialCoefficientSchedule q coefficient).routeInto (gaussianFractionSchedule q .reciprocal)
    (reciprocalRecordRoute q)).routeInto (fractionConstantSchedule q) AddressedGate.copy

/-- The rational zero record has only the denominator unit bit set. -/
theorem zeroFractionRecord_bit (q : ℕ) (b : Fin (F q)) :
    gaussianFractionRecordBits (GaussianFraction.ofInt 0 0) b =
      decide (b.val = 2 * 2 ^ q) := by
  obtain ⟨row, bit, he⟩ := exists_block_address b
  have e : b = ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ := Fin.ext he
  rw [e, gaussianFractionRecordBits_at]
  fin_cases row
  · change modularBit (↑(0 : ℤ) : ZMod (2 ^ (2 ^ q))) bit =
      decide (0 * 2 ^ q + bit.val = 2 * 2 ^ q)
    have h := bit.isLt
    rw [zero_mul, zero_add, Int.cast_zero, decide_eq_false (by omega)]
    simp [modularBit]
  · change modularBit (↑(0 : ℤ) : ZMod (2 ^ (2 ^ q))) bit =
      decide (1 * 2 ^ q + bit.val = 2 * 2 ^ q)
    have h := bit.isLt
    rw [one_mul, Int.cast_zero, decide_eq_false (by omega)]
    simp [modularBit]
  · change modularBit (↑(1 : ℤ) : ZMod (2 ^ (2 ^ q))) bit =
      decide (2 * 2 ^ q + bit.val = 2 * 2 ^ q)
    rw [Int.cast_one, modularBit_one]
    exact decide_eq_decide.mpr (by omega)

private theorem reciprocalRecord_loaded {q : ℕ} (read : ℕ → Bool) (x : GaussianFraction)
    (hread : ∀ i : Fin (F q), read i.val = gaussianFractionRecordBits x i) :
    (fun i : Fin (gaussianFractionSchedule q .reciprocal).literalCount =>
      (reciprocalRecordRoute q i.val).eval read) =
    binaryBitInputs (gaussianFractionLiteralCount q .reciprocal)
      (gaussianFractionRecordBits x) (gaussianFractionRecordBits (GaussianFraction.ofInt 0 0)) := by
  funext i
  simp only [reciprocalRecordRoute, binaryBitInputs, carryInputs, Fin.val_cast]
  by_cases h : i.val < F q
  · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
    exact hread ⟨i.val, h⟩
  · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval, zeroFractionRecord_bit]
    change decide (i.val = F q + 2 * 2 ^ q) = decide (i.val - F q = 2 * 2 ^ q)
    exact decide_eq_decide.mpr (by omega)


/-- Take the reciprocal of one exact Gaussian fraction record. -/
abbrev gaussianFractionReciprocalSchedule (q : ℕ) : LayerSchedule :=
  (bitSource (F q)).routeInto (gaussianFractionSchedule q .reciprocal) (reciprocalRecordRoute q)

/-- The result is the shared squared-norm representation of the inverse. -/
theorem gaussianFractionReciprocalSchedule_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) (x : GaussianFraction)
    (hn : 0 < x.squaredNumeratorNorm) (i : Fin (F q)) :
    (gaussianFractionReciprocalSchedule q).circuit.eval (gaussianFractionRecordBits x) i =
      gaussianFractionRecordBits x.inv i := by
  let A := bitSource (F q)
  let input := gaussianFractionRecordBits (q := q) x
  have h := reciprocalRecord_loaded (A.contents input 0) x (bitSource_contents input)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, h,
    ← LayerSchedule.eval_eq_contents]
  exact gaussianFractionRecord_eval hq .reciprocal x (GaussianFraction.ofInt 0 0) (fun _ => hn) i

/-- The additional address just writes the unused denominator unit. -/
theorem gaussianFractionReciprocalDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => gaussianFractionReciprocalSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let f := (c 3).mul n
  apply (LayerDirectory.source f).routeInto (gaussianFractionDirectory hq .reciprocal)
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let m := f.comp hs
  exact .branch (hw.lt m) (.copy hw) (.test (hw.eq (m.add ((c 2).mul w))))

/-- Every output word is the exact reciprocal constant when the selected coefficient is nonzero. -/
theorem coefficientReciprocalSchedule_eval {q : ℕ} (hq : 3 ≤ 2 ^ q)
    (p : GaussianScaledPolynomial) (k : Fin (2 ^ q)) (h : 0 < (p.readCoeff
      k.val).squaredNumeratorNorm)
    (j : Fin (W q)) :
    let I := GaussianScaledPolynomial.constant (p.readCoeff k.val).inv
    (polynomialCoefficientReciprocalSchedule q k.val).circuit.eval
      (polynomialWithDenominatorBits (p.numerator.map (gaussianWordReduction q)) p.denominator) j =
      polynomialWithDenominatorBits (I.numerator.map (gaussianWordReduction q)) I.denominator
        j := by
  intro I
  let A := polynomialCoefficientSchedule q k.val
  let R := gaussianFractionSchedule q .reciprocal
  let S := A.routeInto R (reciprocalRecordRoute q)
  let C := fractionConstantSchedule q
  let x := p.readCoeff k.val
  let y := GaussianFraction.ofInt 0 0
  let input := polynomialWithDenominatorBits (p.numerator.map (gaussianWordReduction q))
    p.denominator
  have eA : ∀ i : Fin (F q), A.contents input A.depth i.val = gaussianFractionRecordBits x i :=
    fun i => (A.eval_eq_contents input i).symm.trans (gaussianPolynomialCoefficient_bits p k i)
  have eR := reciprocalRecord_loaded (A.contents input A.depth) x eA
  have load : (fun i : Fin C.literalCount => (AddressedGate.copy i.val).eval (S.contents
    input S.depth)) =
      gaussianFractionRecordBits x.inv := by
    funext i
    rw [AddressedGate.eval, LayerSchedule.routeInto_contents, eR, ← R.eval_eq_contents]
    exact gaussianFractionRecord_eval hq .reciprocal x y (fun _ => h) i
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change C.contents _ C.depth j.val = _
  rw [load, ← C.eval_eq_contents]
  exact fractionConstantSchedule_eval x.inv j

/-- Both the reciprocal initialization and the coefficient read use compact addresses. -/
theorem polynomialCoefficientReciprocalDirectory {q coefficient : List Bool → ℕ}
    (hq : UnaryFn q) (hk : DirectoryNat coefficient) :
    LayerDirectory (fun x => polynomialCoefficientReciprocalSchedule (q x) (coefficient x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let f := (c 3).mul n
  have A : LayerDirectory (fun x => (polynomialCoefficientSchedule (q x) (coefficient x)).routeInto
      (gaussianFractionSchedule (q x) .reciprocal) (reciprocalRecordRoute (q x))) := by
    apply (polynomialCoefficientDirectory hq hk).routeInto (gaussianFractionDirectory hq
      .reciprocal)
    intro shape layer wire hs _ hw
    let w := n.comp hs
    let m := f.comp hs
    exact .branch (hw.lt m) (.copy hw) (.test (hw.eq (m.add ((c 2).mul w))))
  apply A.routeInto (fractionConstantDirectory hq)
  intro shape layer wire hs _ hw
  exact .copy hw

end RelativizedClasses