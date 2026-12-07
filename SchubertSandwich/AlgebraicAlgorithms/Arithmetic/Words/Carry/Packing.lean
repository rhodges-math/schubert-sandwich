import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.Layers

/-! # The two input words and the certified carry into each bit -/

namespace RelativizedClasses

/-- Pack the low-to-high bit lists of the two operands into consecutive input blocks. -/
def carryInputs {n : ℕ} (u v : Fin n → Bool) (i : Fin (2 * n)) : Bool :=
  if h : i.val < n then u ⟨i.val, h⟩ else v ⟨i.val - n, by omega⟩

/-- The initial layer holds the first input at the first word positions. -/
theorem carryInputs_initial_left {q : ℕ} (u v : Fin (2 ^ q) → Bool)
    (i : Fin (2 ^ q)) :
    (carryReductionSchedule q).contents (carryInputs u v) 0 i.val = u i := by
  have hi : i.val < 2 * 2 ^ q := by omega
  simp [LayerSchedule.contents, carryInputs, hi, i.isLt]

/-- The initial layer holds the second input at the next word positions. -/
theorem carryInputs_initial_right {q : ℕ} (u v : Fin (2 ^ q) → Bool)
    (i : Fin (2 ^ q)) :
    (carryReductionSchedule q).contents (carryInputs u v) 0 (2 ^ q + i.val) = v i := by
  have hi : 2 ^ q + i.val < 2 * 2 ^ q := by omega
  have hright : ¬ 2 ^ q + i.val < 2 ^ q := by omega
  simp [LayerSchedule.contents, carryInputs, hi, hright]

/-- Every carry reduction layer copies the original input words. -/
theorem carryReduction_preserves_input {q wire : ℕ} (input : Fin (2 * 2 ^ q) → Bool)
    (hw : wire < 2 * 2 ^ q) (layer : ℕ) (hl : layer ≤ 2 * q + 1) :
    (carryReductionSchedule q).contents input layer wire =
      (carryReductionSchedule q).contents input 0 wire := by
  let n := 2 ^ q
  have hn : 0 < n := Nat.pow_pos (by decide)
  have hbase : 2 * n ≤ carryBankSize n := by
    simpa only [carryBankSize, mul_one] using Nat.mul_le_mul_left (2 * n) (show 1 ≤ n by omega)
  have hbank : wire / carryBankSize (2 ^ q) = 0 := Nat.div_eq_of_lt (hw.trans_le hbase)
  have hw' : wire < carryWidth n := hw.trans_le (carry_inputs_le_width hn)
  induction layer with
  | zero => rfl
  | succ layer ih =>
    have hs : layer < 2 * q + 1 := Nat.lt_of_succ_le hl
    have hgate : (carryReductionSchedule q).gate layer wire = .copy wire := by
      change (if layer = 0 then carryLoadGate (2 ^ q) wire
        else if layer % 2 = 1 then carryProductFirstGate (2 ^ q) wire
        else carryProductSecondGate (2 ^ q) wire) = _
      split
      · simp [carryLoadGate, hbank]
      · split
        · simp [carryProductFirstGate, hbank]
        · simp [carryProductSecondGate, hbank]
    change (if layer < 2 * q + 1 ∧ wire < carryWidth n then
      ((carryReductionSchedule q).gate layer wire).eval
        ((carryReductionSchedule q).contents input layer) else false) = _
    rw [ite_eq_left ⟨hs, hw'⟩, hgate, AddressedGate.eval]
    exact ih hs.le

/-- The final generate register at column zero is the exact carry into the named output bit. -/
theorem carryReduction_generate {q : ℕ} (u v : Fin (2 ^ q) → Bool) (i : Fin (2 ^ q)) :
    let n := 2 ^ q
    let S := carryReductionSchedule q
    S.contents (carryInputs u v) S.depth (carryWire n 1 i.val 0) =
      lookaheadCarry false (List.ofFn u) (List.ofFn v) i.val := by
  let n := 2 ^ q
  let S := carryReductionSchedule q
  let input := carryInputs u v
  let read := S.contents input 0
  let L := (List.zipWith CarryBlock.ofBitsOr (List.ofFn u) (List.ofFn v)).take i.val
  have hlen : L.length = i.val := by simp [L]
  have hleaf (j : ℕ) :
      (if j < i.val then CarryBlock.ofBitsOr (read j) (read (n + j)) else 1) = L.getD j 1 := by
    by_cases hj : j < i.val
    · have hL : j < L.length := hlen ▸ hj
      let k : Fin n := ⟨j, hj.trans i.isLt⟩
      rw [ite_eq_left hj, List.getD_eq_getElem _ _ hL]
      change CarryBlock.ofBitsOr (read k.val) (read (n + k.val)) = _
      dsimp only [read, S, input, n]
      rw [carryInputs_initial_left u v k, carryInputs_initial_right u v k]
      simp [L, k]
    · rw [ite_eq_right hj, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  have hblocks := carryReduction_layers input i.isLt (level := q) (column := 0)
    le_rfl (by simp)
  change carryRegisterBlock n (S.contents input S.depth) i.val 0 =
    carryProductLevel (fun j => if j < i.val then CarryBlock.ofBitsOr (read j) (read
      (n + j)) else 1)
      q 0 at hblocks
  rw [show (fun j => if j < i.val then CarryBlock.ofBitsOr (read j) (read (n + j)) else 1) =
      (fun j => L.getD j 1) from funext hleaf] at hblocks
  have hcarry := congrArg (fun c : CarryBlock => c.eval false) hblocks
  calc
    S.contents input S.depth (carryWire n 1 i.val 0) =
        (carryRegisterBlock n (S.contents input S.depth) i.val 0).eval false := by
      simp [carryRegisterBlock, CarryBlock.eval]
    _ = (carryProductLevel (fun j => L.getD j 1) q 0).eval false := hcarry
    _ = _ := lookaheadCarry_ofBitsOr false (List.ofFn u) (List.ofFn v) i.val q (by simp)

end RelativizedClasses
