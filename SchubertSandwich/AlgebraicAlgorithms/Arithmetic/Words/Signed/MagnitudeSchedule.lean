import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Subtract
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.Mux
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.CarriedRegisters

/-! # Final sign and magnitude bits from a signed modular word -/

namespace RelativizedClasses

/-- Prepare the two's-complement word for negation while carrying the input. -/
def signedNegationRoute (q i : ℕ) : AddressedGate :=
  if i < 2 ^ q then .constant false else .copy (i - 2 ^ q)

/-- The result and the retained original are both available for the selector. -/
abbrev signedNegationFrame (q : ℕ) : LayerSchedule :=
  (bitSource (2 ^ q)).routeInto ((wordSubtractSchedule q).carryAlong (2 ^ q))
    ((wordSubtractSchedule q).carryRoute (signedNegationRoute q) AddressedGate.copy)

private theorem signedNegationRoute_packed {q : ℕ} (x : ZMod (2 ^ (2 ^ q))) :
    (fun i : Fin (wordSubtractSchedule q).literalCount =>
      (signedNegationRoute q i.val).eval ((bitSource (2 ^ q)).contents (modularBit x) 0)) =
      carryInputs (modularBit 0) (modularBit x) := by
  funext i
  unfold signedNegationRoute carryInputs
  by_cases h : i.val < 2 ^ q
  · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
    simp only [modularBit, ZMod.val_zero, Nat.zero_testBit]
  · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
    exact bitSource_contents (modularBit x) ⟨i.val - 2 ^ q, by
      have hi : i.val < 2 * 2 ^ q := i.isLt
      omega⟩

/-- The two banks hold the signed negation and the unchanged input. -/
theorem signedNegationFrame_contents {q : ℕ} (x : ZMod (2 ^ (2 ^ q))) (i : Fin (2 ^ q)) :
    let S := signedNegationFrame q
    S.contents (modularBit x) S.depth i.val = modularBit (-x) i ∧
    S.contents (modularBit x) S.depth ((wordSubtractSchedule q).width + i.val) = modularBit
      x i := by
  dsimp only
  change ((bitSource _).routeInto ((wordSubtractSchedule q).carryAlong (2 ^ q))
    ((wordSubtractSchedule q).carryRoute (signedNegationRoute q) AddressedGate.copy)).contents
      _ _ _ = _ ∧ _
  rw [LayerSchedule.routeCarryAlong_contents, signedNegationRoute_packed]
  have eq : (fun i : Fin (2 ^ q) => (AddressedGate.copy i.val).eval
      ((bitSource (2 ^ q)).contents (modularBit x) 0)) = modularBit x :=
    funext (bitSource_contents (modularBit x))
  rw [eq]
  constructor
  · rw [LayerSchedule.carryAlong_core _ _ _ (i.isLt.trans_le (wordSubtractSchedule
    q).resultCount_le),
      ← LayerSchedule.eval_eq_contents, wordSubtractSchedule_eval, zero_sub]
  · exact LayerSchedule.carryAlong_retained _ _ _ le_rfl _

/-- Use the sign as the selector and preserve it at the start of either result. -/
def signedMagnitudeRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let W := (wordSubtractSchedule q).width
  let sign := W + (n - 1)
  if wire = 0 then .copy sign
  else
    let localBit := (wire - 1) % (n + 1)
    if localBit = 0 then .copy sign
    else if wire - 1 < n + 1 then .copy (localBit - 1)
    else .copy (W + (localBit - 1))

/-- Return a sign bit followed by little-endian magnitude bits. -/
abbrev signedMagnitudeSchedule (q : ℕ) : LayerSchedule :=
  (signedNegationFrame q).routeInto (wordMuxSchedule (2 ^ q + 1)) (signedMagnitudeRoute q)

private def withSign {n : ℕ} (sign : Bool) (magnitude : Fin n → Bool) (i : Fin (n + 1)) : Bool :=
  if _zero : i.val = 0 then sign else magnitude ⟨i.val - 1, by
    have hi := i.isLt
    omega⟩

private theorem signedMagnitudeRoute_packed {q : ℕ} (x : ZMod (2 ^ (2 ^ q))) :
    let high : Fin (2 ^ q) := ⟨2 ^ q - 1, by have h := Nat.two_pow_pos q; omega⟩
    let sign := modularBit x high
    (fun i : Fin (wordMuxSchedule (2 ^ q + 1)).literalCount =>
      (signedMagnitudeRoute q i.val).eval ((signedNegationFrame q).contents
        (modularBit x) (signedNegationFrame q).depth)) =
      wordMuxInputs sign (withSign sign (modularBit (-x))) (withSign sign (modularBit x)) := by
  dsimp only
  let n := 2 ^ q
  let high : Fin n := ⟨n - 1, by have h := Nat.two_pow_pos q; omega⟩
  let S := signedNegationFrame q
  let W := (wordSubtractSchedule q).width
  let read := S.contents (modularBit x) S.depth
  let sign := modularBit x high
  have hsign : read (W + (n - 1)) = sign := (signedNegationFrame_contents x high).2
  funext i
  change (if i.val = 0 then AddressedGate.copy (W + (n - 1))
    else if (i.val - 1) % (n + 1) = 0 then .copy (W + (n - 1))
    else if i.val - 1 < n + 1 then .copy ((i.val - 1) % (n + 1) - 1)
    else .copy (W + ((i.val - 1) % (n + 1) - 1))).eval read =
      wordMuxInputs sign (withSign sign (modularBit (-x))) (withSign sign (modularBit x)) i
  unfold wordMuxInputs
  by_cases hz : i.val = 0
  · rw [ite_eq_left hz, dite_eq_left hz, AddressedGate.eval, hsign]
  · rw [ite_eq_right hz, dite_eq_right hz]
    have hlen : i.val < 1 + 2 * (n + 1) := i.isLt
    by_cases hfirst : i.val - 1 < n + 1
    · rw [Nat.mod_eq_of_lt hfirst, dite_eq_left hfirst]
      by_cases hzero : i.val - 1 = 0
      · rw [ite_eq_left hzero, AddressedGate.eval, hsign]
        simp only [withSign, dite_eq_left hzero]
      · rw [ite_eq_right hzero, ite_eq_left hfirst, AddressedGate.eval]
        simp only [withSign, dite_eq_right hzero]
        exact (signedNegationFrame_contents x (⟨i.val - 1 - 1, by omega⟩ : Fin n)).1
    · have hlast : i.val - 1 - (n + 1) < n + 1 := by omega
      have hm : (i.val - 1) % (n + 1) = i.val - 1 - (n + 1) := by
        conv_lhs => rw [show i.val - 1 = (n + 1) + (i.val - 1 - (n + 1)) by omega]
        rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlast]
      rw [hm, dite_eq_right hfirst]
      by_cases hzero : i.val - 1 - (n + 1) = 0
      · rw [ite_eq_left hzero, AddressedGate.eval, hsign]
        have hzero' : i.val - 1 - (2 ^ q + 1) = 0 := hzero
        simp only [withSign, dite_eq_left hzero']
      · rw [ite_eq_right hzero, ite_eq_right hfirst, AddressedGate.eval]
        have hzero' : i.val - 1 - (2 ^ q + 1) ≠ 0 := hzero
        simp only [withSign, dite_eq_right hzero']
        exact (signedNegationFrame_contents x (⟨i.val - 1 - (n + 1) - 1, by omega⟩ : Fin n)).2

private theorem signedWord_natAbs_lt {q : ℕ} {x : ℤ} (hx : signedWordFits (2 ^ q) x) :
    x.natAbs < 2 ^ (2 ^ q) := by
  have he : (2 : ℤ) ^ (2 ^ q - 1) < (2 : ℤ) ^ (2 ^ q) :=
    pow_lt_pow_right₀ (by decide) (by have h := Nat.two_pow_pos q; omega)
  have ha : |x| < (2 : ℤ) ^ (2 ^ q) := abs_lt.mpr ⟨by linarith [hx.1], hx.2.trans he⟩
  rw [← Int.natCast_natAbs] at ha
  exact_mod_cast ha

/-- The sign and magnitude encoding agrees with the specified signed output format. -/
theorem signedMagnitudeSchedule_eval {q : ℕ} (x : ℤ) (hx : signedWordFits (2 ^ q) x)
    (i : Fin (2 ^ q + 1)) :
    (signedMagnitudeSchedule q).circuit.eval (modularBit (x : ZMod (2 ^ (2 ^ q)))) i =
      withSign (decide (x < 0)) (fun j => x.natAbs.testBit j.val) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, signedMagnitudeRoute_packed,
    ← LayerSchedule.eval_eq_contents, wordMuxSchedule_eval, modularBit_sign_width
      (Nat.two_pow_pos q) hx]
  have hMag (j : Fin (2 ^ q)) :
      modularBit (x.natAbs : ZMod (2 ^ (2 ^ q))) j = x.natAbs.testBit j.val := by
    rw [modularBit, ZMod.val_natCast, Nat.mod_eq_of_lt (signedWord_natAbs_lt hx)]
  have hm : modularBit (x.natAbs : ZMod (2 ^ (2 ^ q))) = fun j => x.natAbs.testBit j.val :=
    funext hMag
  by_cases h : x < 0
  · have he : -(x : ZMod (2 ^ (2 ^ q))) = (x.natAbs : ZMod (2 ^ (2 ^ q))) := by
      rw [← Int.cast_neg, ← Int.natAbs_neg x, ← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
    simp only [h, decide_true, ite_true, he, hm]
  · have he : (x : ZMod (2 ^ (2 ^ q))) = (x.natAbs : ZMod (2 ^ (2 ^ q))) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg (by omega)]
    simp only [h, decide_false, Bool.false_eq_true, ite_false, he, hm]

end RelativizedClasses
