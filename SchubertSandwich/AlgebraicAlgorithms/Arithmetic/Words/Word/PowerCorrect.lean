import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerRounds

/-! # Correctness of the modular power schedule -/

namespace RelativizedClasses

private theorem pow_truncatedExponent_step {M : Type*} [Monoid M] (x : M) (exponent round : ℕ) :
    x ^ (exponent % (2 ^ round)) * (if exponent.testBit round then x ^ (2 ^ round) else 1) =
      x ^ (exponent % (2 ^ (round + 1))) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  by_cases h : exponent / 2 ^ round % 2 = 1
  · simp [h, pow_add]
  · have hr : exponent / 2 ^ round % 2 = 0 := by
      have hm := Nat.mod_lt (exponent / 2 ^ round) (by decide : 0 < 2)
      omega
    simp [hr]

private theorem pow_square_step {M : Type*} [Monoid M] (x : M) (round : ℕ) :
    x ^ (2 ^ round : ℕ) * x ^ (2 ^ round : ℕ) = x ^ (2 ^ (round + 1) : ℕ) := by
  rw [← pow_add, Nat.pow_succ, Nat.mul_two]

private theorem powerSchedule_boundary_correct {q exponent rounds round : ℕ} (hr : round ≤ rounds)
    (x : ZMod (2 ^ (2 ^ q))) (b : Fin 2) (i : Fin (2 ^ q)) :
    (powerSchedule q exponent rounds).contents (modularBit x) (powerRoundBoundary q round)
      (b.val * (productSchedule q).width + i.val) =
      modularBit (if b.val = 0 then x ^ (exponent % (2 ^ round)) else x ^ (2 ^ round : ℕ)) i := by
  induction round generalizing b i with
  | zero =>
    rw [powerSchedule_seed]
    simp only [pow_zero, Nat.mod_one, pow_one]
  | succ r ih =>
    have hr' : r < rounds := by omega
    have hR : r ≤ rounds := hr'.le
    have hacc (i : Fin (2 ^ q)) :
        (powerSchedule q exponent rounds).contents (modularBit x) (powerRoundBoundary q r) i.val =
          modularBit (x ^ (exponent % (2 ^ r))) i := by
      simpa using ih hR (0 : Fin 2) i
    have hbase (i : Fin (2 ^ q)) :
        (powerSchedule q exponent rounds).contents (modularBit x) (powerRoundBoundary q r)
          ((productSchedule q).width + i.val) = modularBit (x ^ (2 ^ r : ℕ)) i := by
      simpa using ih hR (1 : Fin 2) i
    rw [powerSchedule_round hr' _ _ _ hacc hbase, pow_truncatedExponent_step, pow_square_step]

/-- The checked power schedule computes an exact modular power once its
round count covers the exponent's bits. -/
theorem powerSchedule_eval {q exponent rounds : ℕ} (h : exponent < 2 ^ rounds)
    (x : ZMod (2 ^ (2 ^ q))) (i : Fin (2 ^ q)) :
    (powerSchedule q exponent rounds).circuit.eval (modularBit x) i = modularBit (x ^
      exponent) i := by
  rw [LayerSchedule.eval_eq_contents]
  have hc := powerSchedule_boundary_correct (round := rounds) (rounds := rounds)
    (exponent := exponent) le_rfl x (0 : Fin 2) i
  change (powerSchedule q exponent rounds).contents (modularBit x) (powerRoundBoundary q
    rounds) i.val = _
  simpa only [Fin.val_zero, zero_mul, zero_add, ite_true, Nat.mod_eq_of_lt h] using hc

end RelativizedClasses
