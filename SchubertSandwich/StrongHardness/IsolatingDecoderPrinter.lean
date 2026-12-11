import SchubertSandwich.StrongHardness.IsolatingDecoderPass
import SchubertSandwich.StrongHardness.IsolatingDecoderNP
import SchubertSandwich.StrongHardness.PolynomialIteration
import SchubertSandwich.StrongHardness.UniformNPTests
import SchubertSandwich.RelativizedClasses.TimedOracleBooleanUpdate

/-! # A polynomial-clock SAT-oracle printer for the decoder pass

One isolation query per coordinate is decided by a fixed SAT-oracle test, and the answered bit
is appended to the accumulator. The pass is iterated once per coordinate.
-/

namespace StrongHardness

open Complexity RelativizedClasses

/-- A natural polynomial at an argument bounded by a power is bounded by a power. -/
theorem natPolynomial_eval_le_of_le (q : Polynomial ℕ) {a A N u : ℕ}
    (h : a ≤ A * (N + 1) ^ u) :
    q.eval a ≤ q.eval 1 * (A + 1) ^ q.natDegree * (N + 1) ^ (u * q.natDegree) := by
  have hpos : 1 ≤ (N + 1) ^ u := Nat.one_le_pow _ _ (Nat.succ_pos N)
  have ha : a + 1 ≤ (A + 1) * (N + 1) ^ u := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc
    q.eval a ≤ q.eval 1 * (a + 1) ^ q.natDegree := natPolynomial_eval_le q a
    _ ≤ q.eval 1 * ((A + 1) * (N + 1) ^ u) ^ q.natDegree :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _)
    _ = _ := by rw [mul_pow, ← pow_mul, Nat.mul_assoc]

/-- One fixed SAT-oracle machine runs the decoder pass in polynomial time whenever the
isolation queries of the input read off the bits of the word. -/
theorem isolatingPassPrinter {check : List Bool → Bool}
    (hcheck : (fun x => [check x]) ∈ FP) (certLength : Polynomial ℕ) :
    ∃ (C e l : ℕ) (M : TimedOracleMachine l), ∀ raw word : List Bool, 0 < word.length →
      decoderInputLength raw = word.length →
      (∀ i (hi : i < word.length),
        decoderQueryAt raw i ∈ isolationQueryLanguage check certLength ↔ word[i] = true) →
      M.PrintsWithin SAT.language raw [] (decoderState true raw word)
        (C * (raw.length + 1) ^ e) := by
  obtain ⟨_, F, q, hF⟩ := mem_FP_iff_computesInTime_polynomial.mp decoderQuery_mem_FP
  obtain ⟨p, hprogram⟩ :=
    TimedOracleMachine.exists_booleanUpdateMachine decoderQuery_mem_FP decoderNext_mem_FP
  obtain ⟨d, D, hD, hcorrect⟩ :=
    exists_uniformNPTest (isolationQueryLanguage_mem_NP hcheck certLength)
  obtain ⟨C_D, _, hD⟩ := hD
  obtain ⟨k, step, hstep⟩ := hprogram D.machine
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = q.eval 1 * (9 + 1) ^ q.natDegree := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = p.eval 1 * (9 + 1) ^ p.natDegree + 384 * C_D * ((Q + 1) ^ d + 1) :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = max p.natDegree (q.natDegree * d) := ⟨_, rfl⟩
  obtain ⟨C, _, l, machine, hprint⟩ := exists_polynomialTimedIterator step 1 v 1 9 1 B
  refine ⟨C, 3 * (max 1 v + 2) + 1, l, machine, fun raw word hpos hw hbits => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = raw.length := ⟨_, rfl⟩
  have hWN : word.length ≤ N := by
    have h := pairFst_length_le raw
    unfold decoderInputLength at hw
    omega
  have hlen (i : ℕ) : (decoderRun raw word i).length ≤ 9 * (N + 1) ^ 1 := by
    have h := decoderRun_length_le raw word i
    rw [pow_one]
    omega
  have hsteps (i : ℕ) (hi : i < word.length) :
      step.PrintsWithin SAT.language (decoderRun raw word i) []
        (decoderRun raw word (i + 1)) (B * (N + 1) ^ v) := by
    let arg := decoderQueryAt raw i
    have hq : decoderQuery (decoderRun raw word i) = pair arg [] :=
      decoderQuery_run raw word hi.le
    obtain ⟨bit, htest⟩ := hD arg [] (by simp)
    have hibit : word[i] = bit := by
      have h := ((D.accepts_iff_of_printsWithin SAT.language htest).symm.trans
        (hcorrect arg)).trans (hbits i hi)
      cases bit <;> cases hwi : word[i] <;> simp_all
    have hex := hstep SAT.language (decoderRun raw word i) arg [] bit _ hq htest
    simp only [pairFst_pair, pairSnd_pair, List.getElem?_cons_zero, Option.getD_some] at hex
    rw [← hibit, decoderNext_run raw word hw hi] at hex
    obtain ⟨t, ht, htr⟩ := hex
    refine ⟨t, ht.trans ?_, htr⟩
    have hlen' := hlen i
    have hpre : p.eval (decoderRun raw word i).length ≤
        p.eval 1 * (9 + 1) ^ p.natDegree * (N + 1) ^ v := by
      have h := natPolynomial_eval_le_of_le p hlen'
      rw [Nat.one_mul] at h
      exact h.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos N) (hv ▸ le_max_left _ _)))
    have hqbound : arg.length ≤ Q * (N + 1) ^ q.natDegree := by
      have h := (TM.ComputesInTime.output_length_le hF (decoderRun raw word i)).trans
        (natPolynomial_eval_le_of_le q hlen')
      rw [hq, pair_length, Nat.one_mul, ← hQ] at h
      omega
    have hpow : arg.length + 1 ≤ (Q + 1) * (N + 1) ^ q.natDegree := by
      have hpos : 1 ≤ (N + 1) ^ q.natDegree := Nat.one_le_pow _ _ (Nat.succ_pos N)
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have hclock : (arg.length + 1) ^ d ≤ (Q + 1) ^ d * (N + 1) ^ v := by
      calc
        _ ≤ ((Q + 1) * (N + 1) ^ q.natDegree) ^ d := Nat.pow_le_pow_left hpow _
        _ = (Q + 1) ^ d * (N + 1) ^ (q.natDegree * d) := by rw [mul_pow, ← pow_mul]
        _ ≤ _ := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (Nat.succ_pos N) (hv ▸ le_max_right _ _))
    have hpos : 1 ≤ (N + 1) ^ v := Nat.one_le_pow _ _ (Nat.succ_pos N)
    have htime := Nat.mul_le_mul_left (384 * C_D)
      (show (arg.length + 1) ^ d + 1 ≤ ((Q + 1) ^ d + 1) * (N + 1) ^ v by
        rw [Nat.add_mul, Nat.one_mul]
        omega)
    calc
      _ = p.eval (decoderRun raw word i).length +
          (384 * C_D) * ((arg.length + 1) ^ d + 1) := by rw [Nat.mul_assoc]
      _ ≤ _ := (Nat.add_le_add hpre htime).trans_eq (by rw [hB]; ring)
  have hY0 : decoderRun raw word 0 = pair [] raw := by simp [decoderRun]
  have hcount : word.length ≤ 1 * (raw.length + 1) ^ 1 := by
    rw [pow_one, Nat.one_mul]
    omega
  subst hN
  have h := hprint SAT.language raw (decoderRun raw word) word.length hY0 hpos hcount
    (fun i _ => hlen i) hsteps (fun _ hi hi' => decoderRun_stop raw word hi hi')
  rwa [decoderRun_finish raw word hpos] at h

end StrongHardness
