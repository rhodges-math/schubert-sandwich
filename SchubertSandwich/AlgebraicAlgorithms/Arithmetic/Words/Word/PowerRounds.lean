
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerLayout

/-! # Execution of the two modular products within a power schedule -/

namespace RelativizedClasses

/-- Boundary between completed exponentiation rounds. -/
def powerRoundBoundary (q round : ℕ) : ℕ :=
  1 + round * ((productSchedule q).depth + 1)

/-- At the first boundary the low word is one and the second word is the input. -/
theorem powerSchedule_seed {q exponent rounds : ℕ} (x : ZMod (2 ^ (2 ^ q)))
    (b : Fin 2) (i : Fin (2 ^ q)) :
    (powerSchedule q exponent rounds).contents (modularBit x) (powerRoundBoundary q 0)
      (b.val * (productSchedule q).width + i.val) =
        modularBit (if b.val = 0 then 1 else x) i := by
  let P := productSchedule q
  let S := powerSchedule q exponent rounds
  have hwi : i.val < P.width := i.isLt.trans_le P.resultCount_le
  let j : Fin P.width := ⟨i.val, hwi⟩
  have hwire : b.val * P.width + i.val < S.width := block_address_lt b j
  have hstep : 0 < S.depth := by
    change 0 < 1 + rounds * ((productSchedule q).depth + 1)
    omega
  simp only [powerRoundBoundary, Nat.zero_mul, Nat.add_zero]
  change S.contents (modularBit x) 1 (b.val * P.width + j.val) = _
  rw [LayerSchedule.contents, ite_eq_left ⟨hstep, hwire⟩]
  change (powerSeedGate q (b.val * P.width + j.val)).eval (S.contents (modularBit x) 0) = _
  have hgate : powerSeedGate q (b.val * P.width + j.val) =
      if b.val = 0 then .constant (decide (j.val = 0)) else .copy j.val := by
    change (if (b.val * P.width + j.val) % P.width < 2 ^ q then
      if (b.val * P.width + j.val) / P.width = 0 then
        AddressedGate.constant (decide ((b.val * P.width + j.val) % P.width = 0))
      else AddressedGate.copy ((b.val * P.width + j.val) % P.width)
      else AddressedGate.constant false) = _
    rw [block_address_div b j, block_address_mod b j, ite_eq_left i.isLt]
  rw [hgate]
  dsimp only [j]
  by_cases h : b.val = 0
  · simp only [h, ite_true, AddressedGate.eval, modularBit_one]
  · simp only [ite_eq_right h, AddressedGate.eval, LayerSchedule.contents,
      dite_eq_left (show i.val < S.literalCount from i.isLt)]
    rfl

/-- The rewire and two product calls implement one square-and-multiply round. -/
theorem powerSchedule_round {q exponent rounds round : ℕ} (hr : round < rounds)
    (input : Fin (2 ^ q) → Bool) (acc base : ZMod (2 ^ (2 ^ q)))
    (hacc : ∀ i : Fin (2 ^ q),
      (powerSchedule q exponent rounds).contents input (powerRoundBoundary q round) i.val
        = modularBit acc i)
    (hbase : ∀ i : Fin (2 ^ q), (powerSchedule q exponent rounds).contents input
      (powerRoundBoundary q round)
      ((productSchedule q).width + i.val) = modularBit base i)
    (b : Fin 2) (i : Fin (2 ^ q)) :
    (powerSchedule q exponent rounds).contents input (powerRoundBoundary q (round + 1))
      (b.val * (productSchedule q).width + i.val) =
      modularBit (if b.val = 0 then acc * (if exponent.testBit round then base else 1) else
        base * base) i := by
  let P := productSchedule q
  let B := P.replicate 2
  let S := powerSchedule q exponent rounds
  let period := P.depth + 1
  let boundary := powerRoundBoundary q round
  let start := boundary + 1
  let args := powerRoundInputs exponent round acc base
  have hperiod : 0 < period := Nat.zero_lt_succ _
  have hnext : start + B.depth = powerRoundBoundary q (round + 1) := by
    change (1 + round * period + 1) + P.depth = 1 + (round + 1) * period
    rw [Nat.add_mul, Nat.one_mul]
    dsimp only [period]
    omega
  have hdepth : start + B.depth ≤ S.depth := by
    rw [hnext]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hr)) _
  have hstage : boundary < S.depth :=
    (Nat.lt_succ_self boundary).trans_le ((Nat.le_add_right _ _).trans hdepth)
  have hpack : S.contents input start = B.contents (P.packBlocks args) 0 := by
    funext wire
    by_cases hw : wire < S.width
    · let j : Fin (2 * P.width) := ⟨wire, hw⟩
      change (if boundary < S.depth ∧ wire < S.width then
        (S.gate boundary wire).eval (S.contents input boundary) else false) =
        if h : wire < B.literalCount then P.packBlocks args ⟨wire, h⟩ else false
      rw [ite_eq_left ⟨hstage, hw⟩, dite_eq_left hw]
      have hgate : S.gate boundary wire = powerRewireGate q exponent round wire := by
        change (if boundary = 0 then _ else powerRoundGate q exponent (boundary - 1) wire) = _
        have hb : boundary ≠ 0 := by dsimp [boundary, powerRoundBoundary]; omega
        rw [ite_eq_right hb]
        have h : boundary - 1 = round * period := by
          dsimp [boundary, powerRoundBoundary, period, P]
          omega
        rw [h]
        change (if (round * period) % period = 0 then
          powerRewireGate q exponent ((round * period) / period) wire else _) = _
        rw [Nat.mul_mod_left, ite_eq_left (rfl : (0 : ℕ) = 0), Nat.mul_div_cancel _ hperiod]
      rw [hgate]
      exact powerRewireGate_eval acc base (S.contents input boundary) hacc hbase j
    · change S.contents input (boundary + 1) wire = _
      simp [LayerSchedule.contents, hw, show ¬ wire < B.literalCount from hw]
  have hgates (step : ℕ) (hs : step < B.depth) (wire : ℕ) :
      S.gate (start + step) wire = B.gate step wire := by
    have hb : start + step ≠ 0 := by dsimp [start]; omega
    change (if start + step = 0 then _ else powerRoundGate q exponent (start + step - 1) wire) = _
    rw [ite_eq_right hb]
    have hstep : start + step - 1 = round * period + (1 + step) := by
      dsimp [start, boundary, powerRoundBoundary, period, P]
      omega
    rw [hstep]
    change (if (round * period + (1 + step)) % period = 0 then _
      else B.gate ((round * period + (1 + step)) % period - 1) wire) = _
    have hh : 1 + step < period := by
      change step < P.depth at hs
      dsimp [period]
      omega
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hh, ite_eq_right (by omega),
      Nat.add_sub_cancel_left]
  have hrun := S.contents_subschedule B input (P.packBlocks args) start rfl hdepth hgates hpack
    B.depth le_rfl
  let j : Fin P.width := ⟨i.val, i.isLt.trans_le P.resultCount_le⟩
  change S.contents input (powerRoundBoundary q (round + 1)) (b.val * P.width + j.val) = _
  rw [← hnext, hrun, P.replicate_contents args B.depth b j]
  rw [← LayerSchedule.eval_eq_contents P (args b) i]
  by_cases hb : b.val = 0
  · simp only [args, powerRoundInputs, hb, ite_true]
    exact productSchedule_eval _ _ i
  · simp only [args, powerRoundInputs, hb, ite_false]
    exact productSchedule_eval _ _ i

end RelativizedClasses
