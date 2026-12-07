import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.MagnitudeSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames

/-! # Import a signed magnitude input into a modular register word -/

namespace RelativizedClasses

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A sign bit followed by an unsigned little-endian word. -/
def signedInputBits {n : ℕ} (sign : Bool) (magnitude : Fin n → Bool) :
    Fin (n + 1) → Bool := fun i =>
  if h : i.val = 0 then sign else magnitude ⟨i.val - 1, by have hi := i.isLt; omega⟩

/-- Preserve the sign beside both polarities of the magnitude word. -/
abbrev signedInputFrame (q : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let S := signedNegationFrame q
  (bitSource (n + 1)).routeInto (S.carryAlong 1)
    (S.carryRoute (fun i => .copy (i + 1)) (fun _ => .copy 0))

/-- Load the chosen sign, then the two word polarities. -/
def signedInputPickRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  if wire = 0 then .copy (signedNegationFrame q).width
  else if wire - 1 < n then .copy (wire - 1)
  else .copy ((wordSubtractSchedule q).width + (wire - 1 - n))

/-- The sign chooses between the two's-complement polarities of the same magnitude. -/
abbrev signedInputSchedule (q : ℕ) : LayerSchedule :=
  (signedInputFrame q).routeInto (wordMuxSchedule (2 ^ q)) (signedInputPickRoute q)

private theorem signedInputFrame_contents {q : ℕ} (flag : Bool) (x : Word q) :
    let S := signedNegationFrame q
    let F := signedInputFrame q
    let input := signedInputBits flag (modularBit x)
    (∀ i : Fin (2 ^ q), F.contents input F.depth i.val = modularBit (-x) i) ∧
    (∀ i : Fin (2 ^ q), F.contents input F.depth ((wordSubtractSchedule q).width + i.val) =
      modularBit x i) ∧ F.contents input F.depth S.width = flag := by
  intro S F input
  let src := bitSource (2 ^ q + 1)
  have hbits : (fun i : Fin S.literalCount =>
      (AddressedGate.copy (i.val + 1)).eval (src.contents input 0)) = modularBit x := by
    funext i
    let j : Fin (2 ^ q + 1) := ⟨i.val + 1, Nat.add_lt_add_right i.isLt 1⟩
    change src.contents input 0 j.val = _
    rw [bitSource_contents]
    change signedInputBits flag (modularBit x) j = _
    simp only [signedInputBits, j, Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
    rfl
  have hsign : (fun _ : Fin 1 => (AddressedGate.copy 0).eval (src.contents input 0)) = fun _ =>
    flag := by
    funext i
    let j : Fin (2 ^ q + 1) := 0
    change src.contents input 0 j.val = flag
    rw [bitSource_contents]
    rfl
  have hframe := src.routeCarryAlong_contents S 1 (fun i => .copy (i + 1)) (fun _ => .copy 0) input
  change F.contents input F.depth = _ at hframe
  rw [hframe, hbits, hsign]
  refine ⟨fun i => ?_, fun i => ?_, ?_⟩
  · rw [S.carryAlong_core _ _ (i.isLt.trans_le S.literalCount_le)]
    exact (signedNegationFrame_contents x i).1
  · have h : (wordSubtractSchedule q).width + i.val < S.width := by
      apply (Nat.add_lt_add_left i.isLt _).trans_le
      change (wordSubtractSchedule q).width + 2 ^ q ≤ max (2 ^ q) ((wordSubtractSchedule
        q).width + 2 ^ q)
      exact le_max_right _ _
    rw [S.carryAlong_core _ _ h]
    exact (signedNegationFrame_contents x i).2
  · have keep := S.carryAlong_retained (modularBit x) (fun _ : Fin 1 => flag) le_rfl (0 : Fin 1)
    simpa only [Fin.val_zero, Nat.add_zero] using keep

/-- The bit matches the specified sign applied to the modular input word. -/
theorem signedInputSchedule_eval_modular {q : ℕ} (flag : Bool) (x : Word q) (i : Fin (2 ^ q)) :
    (signedInputSchedule q).circuit.eval (signedInputBits flag (modularBit x)) i =
      modularBit (if flag then -x else x) i := by
  let F := signedInputFrame q
  let prior := F.contents (signedInputBits flag (modularBit x)) F.depth
  obtain ⟨negated, original, sign⟩ := signedInputFrame_contents flag x
  have packed : (fun j : Fin (wordMuxSchedule (2 ^ q)).literalCount =>
      (signedInputPickRoute q j.val).eval prior) =
        wordMuxInputs flag (modularBit (-x)) (modularBit x) := by
    funext j
    simp only [signedInputPickRoute, wordMuxInputs]
    by_cases h : j.val = 0
    · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
      exact sign
    · rw [ite_eq_right h, dite_eq_right h]
      by_cases h' : j.val - 1 < 2 ^ q
      · rw [ite_eq_left h', dite_eq_left h', AddressedGate.eval]
        exact negated ⟨j.val - 1, h'⟩
      · rw [ite_eq_right h', dite_eq_right h', AddressedGate.eval]
        exact original ⟨j.val - 1 - 2 ^ q, by have hj : j.val < 1 + 2 * 2 ^ q := j.isLt; omega⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, packed,
    ← LayerSchedule.eval_eq_contents, wordMuxSchedule_eval]
  cases flag <;> rfl

/-- Reduction to a modular word imports all signed integers from their
sign and magnitude bits, including zero and the negative values. -/
theorem signedInputSchedule_eval {q : ℕ} (x : ℤ) (i : Fin (2 ^ q)) :
    (signedInputSchedule q).circuit.eval
      (signedInputBits (decide (x < 0)) (fun j => x.natAbs.testBit j.val)) i =
      modularBit (x : Word q) i := by
  rw [show (fun j : Fin (2 ^ q) => x.natAbs.testBit j.val) = modularBit (x.natAbs : Word q) from
    funext (fun j => (modularBit_natCast x.natAbs j).symm), signedInputSchedule_eval_modular]
  congr 1
  by_cases h : x < 0
  · have hx : -(x.natAbs : ℤ) = x := (Int.eq_neg_natAbs_of_nonpos h.le).symm
    simpa only [h, decide_true, ite_true, Int.cast_neg, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : Word q)) hx
  · have hx : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg (by omega)
    simpa only [h, decide_false, Bool.false_eq_true, ite_false, Int.cast_natCast] using
      congrArg (fun z : ℤ => (z : Word q)) hx

end RelativizedClasses
