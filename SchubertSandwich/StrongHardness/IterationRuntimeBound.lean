import SchubertSandwich.RelativizedClasses.TimedOracleIteration
import SchubertSandwich.StrongHardness.ClockBounds

/-! # Uniform exponents for the timed iteration cost -/

namespace StrongHardness

open Complexity Complexity.TM

/-- The setup exponent depends on the degree of the scratch budget and not on its coefficients. -/
theorem iterationSetup_le_power (p : Polynomial ℕ) {d : ℕ} (hd : p.natDegree ≤ d) :
    ∃ C : ℕ, ∀ n, setupBound p n ≤ C * (n + 1) ^ (3 * (d + 1)) := by
  let A := (polyCoeffs p).sum + p.eval 1 + 4
  let C₀ := 32 * A ^ 3
  let C := C₀ + (p.natDegree + 1) * (4 * C₀ + 4) + 13
  refine ⟨C, fun n => ?_⟩
  let e := (n + 1) ^ (d + 1)
  let F := (n + 1) ^ (3 * (d + 1))
  have hcoef : (polyCoeffs p).length ≤ d + 1 := by
    rw [polyCoeffs_length]
    omega
  have hpow₀ : (n + 1) ^ (polyCoeffs p).length ≤ e :=
    Nat.pow_le_pow_right (Nat.succ_pos n) hcoef
  have hpow₁ : (n + 1) ^ p.natDegree ≤ e :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (hd.trans (Nat.le_succ d))
  have he : n + 1 ≤ e := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.succ_pos d)
  have hF : e ^ 3 = F := by
    dsimp only [e, F]
    rw [← pow_mul, Nat.mul_comm (d + 1) 3]
  have hFpos : 1 ≤ F := Nat.pow_pos (Nat.succ_pos n)
  have hn : n + 1 ≤ F := he.trans (by
    rw [← hF]
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < e by omega) (by decide : 1 ≤ 3))
  have hp := (natPolynomial_eval_le p n).trans (Nat.mul_le_mul_left _ hpow₁)
  have hM : polyM p n + 2 ≤ A * e := by
    have h := Nat.mul_le_mul_left ((polyCoeffs p).sum + 1) hpow₀
    have ht : n + 2 ≤ 3 * e := by omega
    calc
      _ = ((polyCoeffs p).sum + 1) * (n + 1) ^ (polyCoeffs p).length + p.eval n + (n + 2) := by
        unfold polyM
        ac_rfl
      _ ≤ ((polyCoeffs p).sum + 1) * e + p.eval 1 * e + 3 * e :=
        Nat.add_le_add (Nat.add_le_add h hp) ht
      _ = _ := by unfold A; ring
  have hOp : opBudget (polyM p n) ≤ C₀ * F := by
    have h := Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hM 3)
    rw [mul_pow, hF, ← Nat.mul_assoc] at h
    simpa only [opBudget, pow_succ, pow_zero, one_mul, C₀] using h
  have hLayer : layerBudget (polyM p n) + 1 ≤ (4 * C₀ + 4) * F := by
    unfold layerBudget
    have h := Nat.mul_le_mul_left 4 hOp
    rw [Nat.add_mul, Nat.mul_assoc]
    omega
  have hL := Nat.mul_le_mul_left (p.natDegree + 1) hLayer
  rw [← Nat.mul_assoc] at hL
  have heval : 3 * n + 13 ≤ 13 * F := by omega
  change setupBound p n ≤ C * F
  calc
    _ = opBudget (polyM p n) + (p.natDegree + 1) * (layerBudget (polyM p n) +
      1) + (3 * n + 13) := by
      unfold setupBound
      omega
    _ ≤ C₀ * F + ((p.natDegree + 1) * (4 * C₀ + 4)) * F + 13 * F :=
      Nat.add_le_add (Nat.add_le_add hOp hL) heval
    _ = _ := by unfold C; ring

/-- A work reset uses at most a linear amount of time in the tape frontier and result length. -/
theorem iterationTail_linear (k H m : ℕ) :
    tailBound k H m ≤ 64 * (k + 1) * (H + m + 1) := by
  unfold tailBound
  nlinarith

end StrongHardness
