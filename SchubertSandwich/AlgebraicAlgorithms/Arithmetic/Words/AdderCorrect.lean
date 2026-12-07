import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderTail

/-! # Exact output of the fixed-width layered adder -/

namespace RelativizedClasses

open Complexity

private theorem firstXor_preserves_carry {q : ℕ} (input : Fin (2 * 2 ^ q) → Bool)
    (i : Fin (2 ^ q)) (phase : ℕ) (hp : phase ≤ 3) :
    let S := carryReductionSchedule q
    let A := carryAdderSchedule q
    let wire := carryWire (2 ^ q) 1 i.val 0
    A.contents input (S.depth + phase) wire = S.contents input S.depth wire := by
  let S := carryReductionSchedule q
  let A := carryAdderSchedule q
  let n := 2 ^ q
  let wire := carryWire n 1 i.val 0
  have hn : 0 < n := Nat.pow_pos (by decide)
  have hrow : i.val < n + n := by have := i.isLt; omega
  have hw : wire < S.width := carryWire_lt_width (by decide) hrow hn
  have hbank : wire / carryBankSize n = 1 := carryWire_bank hrow hn
  induction phase with
  | zero =>
    change A.contents input S.depth wire = S.contents input S.depth wire
    rw [LayerSchedule.contents_append_initial _ _ _ _ _ _ _ (le_refl S.depth)]
  | succ phase ih =>
    have hphase : phase < 3 := Nat.lt_of_succ_le hp
    change A.contents input (S.depth + phase + 1) wire = S.contents input S.depth wire
    rw [LayerSchedule.contents_append_next _ _ _ _ _ _ (by omega : phase < 7) hw]
    have hgate : carrySumGate n phase wire = .copy wire := by
      rw [carrySumGate, ite_eq_left hphase]
      cases phase with
      | zero => simp [wordXorGate, hbank]
      | succ a =>
        cases a with
        | zero => simp [wordXorGate, hbank]
        | succ b =>
          have hb : b = 0 := by omega
          subst b
          simp [wordXorGate, hbank]
    rw [hgate, AddressedGate.eval]
    exact ih hphase.le

/-- The layered adder computes the fixed-width sum on power-of-two words. -/
theorem carryAdder_eval {q : ℕ} (u v : Fin (2 ^ q) → Bool) (i : Fin (2 ^ q)) :
    (carryAdderSchedule q).circuit.eval (carryInputs u v) i =
      ((addBitsLE false (List.ofFn u) (List.ofFn v)).2.getD i.val false) := by
  let n := 2 ^ q
  let S := carryReductionSchedule q
  let A := carryAdderSchedule q
  let input := carryInputs u v
  let out := A.contents input
  have hn : 0 < n := Nat.pow_pos (by decide)
  have hin : i.val < n := i.isLt
  have hi : i.val < S.width := i.isLt.trans_le (by omega : n ≤ 2 * n) |>.trans_le
    (carry_inputs_le_width hn)
  have h₀ := wordXor_tail_contents (s := S) (n := n) (steps := 7) (results := n)
    (start := 0) le_rfl A.resultCount_le (carrySumGate n) input id (n + ·) i (by decide)
      (fun phase hphase wire => by simp [carrySumGate, hphase])
  have h₃ := wordXor_tail_contents (s := S) (n := n) (steps := 7) (results := n)
    (start := 3) le_rfl A.resultCount_le (carrySumGate n) input
      (carryWire n 4 0) (fun j => carryWire n 1 j 0) i (by decide) (fun phase hphase wire => by
        have hfirst : ¬ 3 + phase < 3 := by omega
        have hsecond : 3 + phase < 6 := by omega
        simp [carrySumGate, hfirst, hsecond])
  have hl : out S.depth i.val = u i := by
    rw [show out S.depth = S.contents input S.depth from
      LayerSchedule.contents_append_initial _ _ _ _ _ _ _ (le_refl S.depth)]
    rw [carryReduction_preserves_input input (by have := i.isLt; omega) S.depth le_rfl]
    exact carryInputs_initial_left u v i
  have hr : out S.depth (n + i.val) = v i := by
    rw [show out S.depth = S.contents input S.depth from
      LayerSchedule.contents_append_initial _ _ _ _ _ _ _ (le_refl S.depth)]
    rw [carryReduction_preserves_input input (by have := i.isLt; omega) S.depth le_rfl]
    exact carryInputs_initial_right u v i
  have hc : out (S.depth + 3) (carryWire n 1 i.val 0) =
      lookaheadCarry false (List.ofFn u) (List.ofFn v) i.val :=
    (firstXor_preserves_carry input i 3 le_rfl).trans (carryReduction_generate u v i)
  have hx : out (S.depth + 3) (carryWire n 4 0 i.val) = xor (u i) (v i) := by
    have he : out (S.depth + 3) (carryWire n 4 0 i.val) =
        xor (out S.depth i.val) (out S.depth (n + i.val)) := h₀
    rw [he, hl, hr]
  rw [LayerSchedule.eval_eq_contents]
  change out (S.depth + 6 + 1) i.val = _
  have hfinal : out (S.depth + 6 + 1) i.val =
      (carrySumGate n 6 i.val).eval (out (S.depth + 6)) :=
    S.contents_append_next 7 n A.resultCount_le (carrySumGate n) input (by decide) hi
  rw [hfinal, show carrySumGate n 6 i.val = .copy (carryWire n 4 0 i.val) by
    simp [carrySumGate, hin]]
  change out (S.depth + 6) (carryWire n 4 0 i.val) = _
  have he := h₃
  change out (S.depth + 3 + 3) (carryWire n 4 0 i.val) =
    xor (out (S.depth + 3) (carryWire n 4 0 i.val))
      (out (S.depth + 3) (carryWire n 1 i.val 0)) at he
  rw [show S.depth + 6 = S.depth + 3 + 3 by omega, he, hx, hc, wordXor_sumBit]
  have hb := lookaheadAdd_eq_addBitsLE false (List.ofFn u) (List.ofFn v) (by simp)
  rw [← hb]
  simp [lookaheadAdd, i.isLt]

/-- Two layers per carry round and eight fixed layers suffice for addition. -/
theorem carryAdder_depth (q : ℕ) : (carryAdderSchedule q).depth = 2 * q + 8 := by
  change 2 * q + 1 + 7 = 2 * q + 8
  omega

/-- The fixed number of register banks gives a quadratic wire bound. -/
theorem carryAdder_width_le (q : ℕ) : (carryAdderSchedule q).width ≤ 2 ^ (2 * q + 4) := by
  change 7 * (2 * 2 ^ q * 2 ^ q) ≤ _
  calc
    7 * (2 * 2 ^ q * 2 ^ q) = (7 * 2) * (2 ^ q * 2 ^ q) := by
      simp only [Nat.mul_assoc]
    _ ≤ 16 * (2 ^ q * 2 ^ q) := Nat.mul_le_mul_right _ (by decide)
    _ = 2 ^ (2 * q + 4) := by
      rw [Nat.two_mul, Nat.pow_add, Nat.pow_add, Nat.mul_comm]

end RelativizedClasses
