import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.DyadicSignedOutput
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.DenseInput

/-! # Ordered sign-and-magnitude words for the two coordinates of every root -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The selected numerator uses the real word first. -/
def rootFractionNumerator (x : GaussianFraction) (imag : Bool) : ℤ :=
  if imag then x.imag else x.real

/-- In row-major order every root has one real and one imaginary row. -/
def dyadicCoordinateRow {count : ℕ} (node : Fin count) (imag : Bool) : Fin (2 * count) :=
  ⟨2 * node.val + imag.toNat, by
    have h := node.isLt
    cases imag
    · change 2 * node.val + 0 < 2 * count
      omega
    · change 2 * node.val + 1 < 2 * count
      omega⟩

private def rowRoot {count : ℕ} (row : Fin (2 * count)) : Fin count :=
  ⟨row.val / 2, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
    simpa only [Nat.mul_comm] using row.isLt)⟩

private def rowImag {count : ℕ} (row : Fin (2 * count)) : Bool :=
  decide (row.val % 2 = 1)

private theorem rowRoot_coordinate {count : ℕ} (node : Fin count) (imag : Bool) :
    rowRoot (dyadicCoordinateRow node imag) = node := by
  apply Fin.ext
  change (2 * node.val + imag.toNat) / 2 = node.val
  rw [Nat.mul_add_div (by decide : 0 < 2)]
  have h : imag.toNat / 2 = 0 := by cases imag <;> decide
  rw [h, Nat.add_zero]

private theorem rowImag_coordinate {count : ℕ} (node : Fin count) (imag : Bool) :
    rowImag (dyadicCoordinateRow node imag) = imag := by
  change decide ((2 * node.val + imag.toNat) % 2 = 1) = imag
  rw [Nat.mul_comm 2 node.val, Nat.mul_add_mod_self_right]
  cases imag <;> rfl

/-- Each row rounds one coordinate and keeps the canonical sign-and-magnitude order. -/
abbrev dyadicOutputBank (q width precision count : ℕ) : LayerSchedule :=
  (dyadicSignedOutputSchedule q width (precision + 2)).replicate (2 * count)

/-- Allocate disjoint divider inputs for the two components of each fraction. -/
def dyadicOutputInputs {q width precision count : ℕ} (roots : Fin count → GaussianFraction) :
    Fin (dyadicOutputBank q width precision count).literalCount → Bool :=
  (dyadicSignedOutputSchedule q width (precision + 2)).packBlocks (fun row =>
    carryInputs (modularBit (rootFractionNumerator (roots (rowRoot row)) (rowImag row) : Word q))
      (modularBit ((roots (rowRoot row)).denominator : Word q)))

/-- Drop the high padding bits of the full-width magnitude registers. -/
def dyadicOutputRoute (q width precision bits wire : ℕ) : AddressedGate :=
  .copy (wire / (bits + 1) * (dyadicSignedOutputSchedule q width (precision + 2)).width + wire %
    (bits + 1))

/-- The final output has the indexed interface's packed sign, coordinate and root indices. -/
abbrev dyadicOutputArray (q width precision count bits : ℕ) : LayerSchedule :=
  (dyadicOutputBank q width precision count).routeInto (bitSource (2 * count * (bits + 1)))
    (dyadicOutputRoute q width precision bits)

private theorem signedInputBits_coordinate {capacity : ℕ} (z : ComplexDyadicNumerators)
    (imag : Bool)
    (bit : Fin (capacity + 1)) :
    signedInputBits (decide (z.coordinate imag < 0)) (fun i : Fin capacity =>
      (z.coordinate imag).natAbs.testBit i.val) bit = z.bit imag bit.val := by
  cases he : bit.val with
  | zero => simp only [signedInputBits, he, dite_true, ComplexDyadicNumerators.bit]
  | succ j =>
    simp only [signedInputBits, he, Nat.succ_ne_zero, dite_false, Nat.succ_sub_one,
      ComplexDyadicNumerators.bit]

/-- Every requested bit is taken from the same ordered list of exact Gaussian fractions. -/
theorem dyadicOutputArray_eval {q width precision count bits : ℕ}
    (hwidth : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (hp : precision + 2 ≤ width) (hbits : bits ≤ 2 ^ q)
    (roots : Fin count → GaussianFraction)
    (hden : ∀ j, (roots j).denominator ≤ 2 ^ width)
    (hnum : ∀ j imag, |(rootFractionNumerator (roots j) imag : ℝ)| ≤ 2 ^ (width - (precision + 2)))
    (hresult : ∀ j imag, signedWordFits (2 ^ q) ((roots j).value.dyadicNumerators precision
      |>.coordinate imag))
    (node : Fin count) (imag : Bool) (bit : Fin (bits + 1)) :
    (dyadicOutputArray q width precision count bits).circuit.eval (dyadicOutputInputs roots)
      ⟨(dyadicCoordinateRow node imag).val * (bits + 1) + bit.val,
        block_address_lt (dyadicCoordinateRow node imag) bit⟩ =
      ((roots node).value.dyadicNumerators precision).bit imag bit.val := by
  let row := dyadicCoordinateRow node imag
  let S := dyadicSignedOutputSchedule q width (precision + 2)
  let i : Fin S.resultCount := bit.castLE (Nat.succ_le_succ hbits)
  let k := i.castLE S.resultCount_le
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  have hd : ((dyadicCoordinateRow node imag).val * (bits + 1) + bit.val) / (bits + 1) = row.val :=
    block_address_div row bit
  have hm : ((dyadicCoordinateRow node imag).val * (bits + 1) + bit.val) % (bits + 1) = bit.val :=
    block_address_mod row bit
  simp only [dyadicOutputRoute, hd, hm, AddressedGate.eval]
  change (S.replicate (2 * count)).contents (dyadicOutputInputs roots) S.depth (row.val *
    S.width + k.val) = _
  rw [dyadicOutputInputs, S.replicate_contents, rowRoot_coordinate, rowImag_coordinate]
  change S.contents _ S.depth i.val = _
  rw [← S.eval_eq_contents _ i]
  let x := roots node
  let a := rootFractionNumerator x imag
  have hf : ⌊(2 : ℚ) ^ (precision + 2) * ((a : ℚ) / x.denominator)⌋ =
      (x.value.dyadicNumerators precision).coordinate imag := by
    cases imag <;> rfl
  have run := dyadicSignedOutputSchedule_eval hwidth a x.denominator x.denominator_pos
    (hden node) (hnum node imag) hp (by rw [hf]; exact hresult node imag) i
  dsimp only at run
  rw [hf] at run
  exact run.trans (signedInputBits_coordinate (x.value.dyadicNumerators precision) imag i)

end RelativizedClasses
