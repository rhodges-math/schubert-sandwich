import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.Reduction
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleRouting

/-! # Modular subtraction by complementing the first operand and the sum -/

namespace RelativizedClasses

private abbrev wordComplement {W : ℕ} (x : ZMod (2 ^ W)) : ZMod (2 ^ W) := -x - 1

/-- Complementing a modular word flips every bit in its fixed-width representation. -/
theorem modularBit_complement {W : ℕ} (x : ZMod (2 ^ W)) (i : Fin W) :
    modularBit (wordComplement x) i = !(modularBit x i) := by
  let _ : NeZero (2 ^ W : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  let k := 2 ^ W - (x.val + 1)
  have hx := x.val_lt
  have hk : k < 2 ^ W := by dsimp [k]; omega
  have hsum : k + x.val + 1 = 2 ^ W := by dsimp [k]; omega
  have hc := congrArg (fun j : ℕ => (j : ZMod (2 ^ W))) hsum
  push_cast at hc
  have hz : (2 : ZMod (2 ^ W)) ^ W = 0 :=
    (Nat.cast_pow 2 W).symm.trans (ZMod.natCast_self _)
  rw [ZMod.natCast_zmod_val, hz] at hc
  have h : (k : ZMod (2 ^ W)) = wordComplement x := by
    calc
      _ = ((k : ZMod (2 ^ W)) + x + 1) - x - 1 := by ring
      _ = _ := by rw [hc]; ring
  rw [← h, modularBit, ZMod.val_natCast, Nat.mod_eq_of_lt hk]
  change (2 ^ W - (x.val + 1)).testBit i.val = _
  rw [Nat.testBit_two_pow_sub_succ hx]
  simp [i.isLt, modularBit]

private def subtractOperandsGate (q wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then .neg wire else .copy wire

private abbrev subtractFromComplement (q : ℕ) : LayerSchedule :=
  (bitSource (2 * 2 ^ q)).routeInto (carryAdderSchedule q) (subtractOperandsGate q)

/-- The complemented input first goes through an adder, and the circuit
complements the result to obtain the difference. -/
abbrev wordSubtractSchedule (q : ℕ) : LayerSchedule :=
  (subtractFromComplement q).routeInto (bitSource (2 ^ q)) AddressedGate.neg

private theorem subtractOperands_eval {q : ℕ} (x y : ZMod (2 ^ (2 ^ q)))
    (i : Fin (2 * 2 ^ q)) :
    (subtractOperandsGate q i.val).eval ((bitSource (2 * 2 ^ q)).contents
      (carryInputs (modularBit x) (modularBit y)) 0) =
      carryInputs (modularBit (wordComplement x)) (modularBit y) i := by
  unfold subtractOperandsGate
  let args := carryInputs (modularBit x) (modularBit y)
  have hread : (bitSource (2 * 2 ^ q)).contents args 0 i.val = args i := by
    change (if h : i.val < 2 * 2 ^ q then args ⟨i.val, h⟩ else false) = args i
    rw [dite_eq_left i.isLt]
  by_cases h : i.val < 2 ^ q
  · rw [ite_eq_left h, AddressedGate.eval]
    rw [hread]
    simp only [args, carryInputs, dite_eq_left h, modularBit_complement]
  · rw [ite_eq_right h, AddressedGate.eval, hread]
    simp only [args, carryInputs, dite_eq_right h]

/-- Subtraction on the modular words is exact for every input word. -/
theorem wordSubtractSchedule_eval {q : ℕ} (x y : ZMod (2 ^ (2 ^ q))) (i : Fin (2 ^ q)) :
    (wordSubtractSchedule q).circuit.eval (carryInputs (modularBit x) (modularBit y)) i =
      modularBit (x - y) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  rw [bitSource_contents, AddressedGate.eval]
  rw [LayerSchedule.routeInto_contents]
  have h : (fun j : Fin (2 * 2 ^ q) => (subtractOperandsGate q j.val).eval
      ((bitSource (2 * 2 ^ q)).contents (carryInputs (modularBit x) (modularBit y)) 0)) =
      carryInputs (modularBit (wordComplement x)) (modularBit y) :=
    funext (subtractOperands_eval x y)
  rw [h, ← LayerSchedule.eval_eq_contents (carryAdderSchedule q) _ i, carryAdder_modularBit,
    ← modularBit_complement]
  congr 1
  change -(-x - 1 + y) - 1 = x - y
  ring

end RelativizedClasses
