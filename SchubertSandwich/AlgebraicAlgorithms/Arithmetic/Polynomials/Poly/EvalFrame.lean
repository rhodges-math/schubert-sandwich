import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.PowerBank
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionSeparated
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.CarriedRegisters

/-! # Scalar power bank with a retained dense polynomial -/

namespace RelativizedClasses

open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The evaluation point is one word before the polynomial's coefficient prefix. -/
abbrev polynomialEvalSource (q : ℕ) : LayerSchedule :=
  bitSource (2 ^ q + 2 ^ q * 2 ^ q)

/-- Pack the evaluation point first and its polynomial's coefficient prefix immediately after it. -/
def polynomialEvalInputs {q : ℕ} (x : Word q) (p : (Word q)[X]) :
    Fin (polynomialEvalSource q).literalCount → Bool :=
  fun i => if h : i.val < 2 ^ q then modularBit x ⟨i.val, h⟩ else
    polynomialPrefixBits p ⟨i.val - 2 ^ q, by
      have hi := i.isLt
      change i.val < 2 ^ q + 2 ^ q * 2 ^ q at hi
      omega⟩

/-- All point powers are computed together, retaining the original coefficients. -/
abbrev polynomialEvalFrame (q : ℕ) : LayerSchedule :=
  let B := powerBank q
  (polynomialEvalSource q).routeInto (B.carryAlong (2 ^ q * 2 ^ q))
    (B.carryRoute .copy (fun wire => .copy (2 ^ q + wire)))

private theorem polynomialEvalFrame_contents {q : ℕ} (x : Word q) (p : (Word q)[X]) :
    (polynomialEvalFrame q).contents (polynomialEvalInputs x p) (polynomialEvalFrame q).depth =
      ((powerBank q).carryAlong _).contents ((powerBank q).carryInputs (modularBit x)
        (polynomialPrefixBits p)) (powerBank q).depth := by
  have h := LayerSchedule.routeCarryAlong_contents (polynomialEvalSource q) (powerBank q)
    (2 ^ q * 2 ^ q) AddressedGate.copy (fun wire => .copy (2 ^ q + wire)) (polynomialEvalInputs x p)
  have hcore : (fun i : Fin (powerBank q).literalCount => (AddressedGate.copy i.val).eval
      ((polynomialEvalSource q).contents (polynomialEvalInputs x p) 0)) = modularBit x := by
    funext i
    have hi : i.val < 2 ^ q := i.isLt
    let j : Fin (polynomialEvalSource q).literalCount := ⟨i.val, hi.trans_le (Nat.le_add_right _ _)⟩
    change (polynomialEvalSource q).contents _ 0 j.val = _
    rw [bitSource_contents]
    exact dite_eq_left hi
  have htail : (fun i : Fin (2 ^ q * 2 ^ q) => (AddressedGate.copy (2 ^ q + i.val)).eval
      ((polynomialEvalSource q).contents (polynomialEvalInputs x p) 0)) = polynomialPrefixBits
        p := by
    funext i
    let j : Fin (polynomialEvalSource q).literalCount :=
      ⟨2 ^ q + i.val, Nat.add_lt_add_left i.isLt _⟩
    change (polynomialEvalSource q).contents _ 0 j.val = _
    rw [bitSource_contents]
    simp only [polynomialEvalInputs, j, Nat.not_lt.mpr (Nat.le_add_right _ _), dite_false,
      Nat.add_sub_cancel_left]
  rw [hcore, htail] at h
  exact h

/-- Each power register contains the corresponding power of the evaluation point. -/
theorem polynomialEvalFrame_power {q : ℕ} (x : Word q) (p : (Word q)[X]) (j bit : Fin (2 ^ q)) :
    (polynomialEvalFrame q).contents (polynomialEvalInputs x p) (polynomialEvalFrame q).depth
      (j.val * (powerSchedule q 0 q).width + bit.val) = modularBit (x ^ j.val) bit := by
  let i := bit.castLE (powerSchedule q 0 q).resultCount_le
  have hw : j.val * (powerSchedule q 0 q).width + bit.val < (powerBank q).width :=
    (block_address_lt j i).trans_le (le_max_right _ _)
  rw [polynomialEvalFrame_contents, LayerSchedule.carryAlong_core _ _ _ hw, powerBank_contents]

/-- The suffix after the powers retains the original polynomial coefficient bits. -/
theorem polynomialEvalFrame_coeff {q : ℕ} (x : Word q) (p : (Word q)[X]) (j bit : Fin (2 ^ q)) :
    (polynomialEvalFrame q).contents (polynomialEvalInputs x p) (polynomialEvalFrame q).depth
      ((powerBank q).width + (j.val * 2 ^ q + bit.val)) = modularBit (p.coeff j.val) bit := by
  rw [polynomialEvalFrame_contents]
  exact ((powerBank q).carryAlong_retained _ _ le_rfl (polynomialPrefixAddress j bit)).trans
    (polynomialPrefixBits_at p j bit)

end RelativizedClasses
