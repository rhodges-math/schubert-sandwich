import SchubertSandwich.RelativizedClasses.ZimandHardness
import Complexitylib.Models.TuringMachine.Composition

/-! # Polynomial-time evaluation of an exponential-time decider on short words -/

namespace RelativizedClasses

open Complexity Polynomial
open Complexity.TM

/-- Deterministic preprocessing followed by a decider, using the time bound
at the output length of the first machine. -/
private theorem compositionTM_decidesInTime_of_bound {nf ng : ℕ} {tmF : TM nf} {tmG : TM ng}
    {f : List Bool → List Bool} {L : Language} {TF TG B : ℕ → ℕ}
    (hF : tmF.ComputesInTime f TF) (hG : tmG.DecidesInTime L TG)
    (hB : ∀ x, TG (f x).length ≤ B x.length) :
    (compositionTM tmF tmG).DecidesInTime (f ⁻¹' L) (fun n => 4 * TF n + 11 + B n) := by
  intro x
  obtain ⟨C, t, ht, hreachF, hhaltF, hrawOutput, hrawHead,
      hvirtual, hscratch, hinputInv, hinputHead, hworkBoundary,
      houtputParked⟩ := compositionFirstTM_boundary_internal tmF ng hF x
  let boundaryInput := transitionInput C.input
  let boundaryWork : Fin (compositionTapeCount nf ng) → Tape :=
    fun i => transitionTape (C.work i)
  let boundaryOutput := transitionTape C.output
  have htail := compositionTailTM_decides_hoareTime_internal (nf := nf)
    tmG hG (f x) (TF x.length + 1)
  obtain ⟨D, u, hu, hreachTail, hhaltTail, hyesTail, hnoTail⟩ :=
    htail boundaryInput boundaryWork boundaryOutput (by
      refine ⟨hrawOutput, (hworkBoundary _).1, ?_, hvirtual, hscratch,
        houtputParked, hinputInv, hinputHead, ?_⟩
      · dsimp only [boundaryWork]
        omega
      · intro i
        exact hworkBoundary (compositionPrefixIdx nf ng i))
  let first := compositionFirstTM tmF ng
  let tail := compositionTailTM nf ng tmG
  let final := phase2Wrap first tail D
  refine ⟨final, t + 1 + u, ?_, ?_, ?_, ?_, ?_⟩
  · have hlen := hF.output_length_le x
    have htime := hB x
    change t + 1 + u ≤ 4 * TF x.length + 11 + B x.length
    omega
  · have hreach := seqTM_reachesIn_of_reachesIn first tail hreachF hhaltF hreachTail
    simp [compositionTM, first, tail, final]
    exact hreach
  · show (compositionTM tmF tmG).halted final
    simpa [compositionTM, first, tail, final] using
      (phase2Wrap_halted_iff first tail D).2 hhaltTail
  · intro hx
    simpa [final, phase2Wrap] using hyesTail hx
  · intro hx
    simpa [final, phase2Wrap] using hnoTail hx

private theorem exponential_time_bound {T : ℕ → ℕ} {c : ℕ}
    (h : T =O (fun n => 2 ^ (c * n))) :
    ∃ A : ℕ, ∀ n, T n ≤ A * 2 ^ (c * n) := by
  obtain ⟨A, N, hA⟩ := BigO.exists_nat_bound h
  let B := (Finset.range N).sup T
  refine ⟨A + B, fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hA n hn).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · have hn' : T n ≤ B := Finset.le_sup (f := T) (Finset.mem_range.mpr (by omega))
    exact hn'.trans ((Nat.le_add_left _ _).trans
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))

/-- Rounding a positive integer up to one binary power costs at most a factor of two. -/
theorem two_pow_clog_le (n : ℕ) : 2 ^ Nat.clog 2 n ≤ 2 * (n + 1) := by
  by_cases hn : 1 < n
  · have hpos := Nat.clog_pos (by decide : 1 < 2) hn
    have hpred := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hn
    have hp0 : 2 ^ (Nat.clog 2 n - 1) ≤ n := by simpa [Nat.pred_eq_sub_one] using hpred.le
    calc
      2 ^ Nat.clog 2 n = 2 ^ (Nat.clog 2 n - 1) * 2 := by
        rw [← Nat.pow_succ]
        simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      _ ≤ (n + 1) * 2 := Nat.mul_le_mul_right _ (hp0.trans (Nat.le_succ _))
      _ = _ := Nat.mul_comm _ _
  · rw [Nat.clog_of_right_le_one (le_of_not_gt hn), pow_zero]
    omega

/-- A polynomial-time word producer of logarithmic output length can be
followed in polynomial time by any fixed exponential-time decider. -/
theorem logarithmic_preimage_mem_P {f : List Bool → List Bool}
    (hf : f ∈ FP) {H : ℕ} (hlen : ∀ x, (f x).length ≤ H * Nat.clog 2 x.length)
    {A : Language} (hA : A ∈ E) : f ⁻¹' A ∈ P := by
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hA
  obtain ⟨kG, G, TG, hG, hTG⟩ := hc
  obtain ⟨D, hD⟩ := exponential_time_bound hTG
  obtain ⟨degree, kF, F, TF, hF, hTF⟩ := hf
  obtain ⟨pF, hpF⟩ := BigO.pow_polynomial_bound hTF
  let B (n : ℕ) := D * (2 * (n + 1)) ^ (c * H)
  have hb (x : List Bool) : TG (f x).length ≤ B x.length := by
    have he : c * (f x).length ≤ c * H * Nat.clog 2 x.length := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (hlen x)
    calc
      _ ≤ D * 2 ^ (c * (f x).length) := hD _
      _ ≤ D * 2 ^ (c * H * Nat.clog 2 x.length) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he)
      _ = D * (2 ^ Nat.clog 2 x.length) ^ (c * H) := by
        rw [← pow_mul, Nat.mul_comm (Nat.clog 2 x.length)]
      _ ≤ B x.length := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_pow_clog_le _) _)
  have hdec := compositionTM_decidesInTime_of_bound hF hG hb
  let p := 4 * pF + 11 + Polynomial.C D * (2 * (X + 1)) ^ (c * H)
  have hp (n : ℕ) : 4 * TF n + 11 + B n ≤ p.eval n := by
    unfold p B
    simp only [eval_add, eval_mul, eval_ofNat, eval_C, eval_pow, eval_X, eval_one]
    have h := hpF n
    omega
  exact Set.mem_iUnion.mpr ⟨p.natDegree, ⟨_, _, _, hdec, BigO.of_polynomial_bound p hp⟩⟩

end RelativizedClasses
