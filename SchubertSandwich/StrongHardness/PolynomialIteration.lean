import SchubertSandwich.StrongHardness.IterationRuntimeBound

/-! # Packaging polynomially bounded timed iteration -/

namespace StrongHardness

open Complexity Complexity.TM RelativizedClasses.TimedOracleMachine

/-- A polynomial width, step clock, and number of iterations give one executor.
Its exponent depends only on the three exponents in the input bounds. -/
theorem exists_polynomialTimedIterator {k : ℕ} (M : RelativizedClasses.TimedOracleMachine k)
    (u v w A B C : ℕ) :
    ∃ coefficient : ℕ, 0 < coefficient ∧
    ∃ l : ℕ, ∃ machine : RelativizedClasses.TimedOracleMachine l,
      ∀ (oracle : Language) (x : List Bool) (Y : ℕ → List Bool) (length : ℕ),
        Y 0 = pair [] x → 0 < length → length ≤ B * (x.length + 1) ^ w →
        (∀ i ≤ length, (Y i).length ≤ A * (x.length + 1) ^ u) →
        (∀ i < length, M.PrintsWithin oracle (Y i) [] (Y (i + 1)) (C * (x.length + 1) ^ v)) →
        (∀ i, 0 < i → i ≤ length → ((Y i).head? = some true ↔ i = length)) →
        machine.PrintsWithin oracle x [] (Y length)
          (coefficient * (x.length + 1) ^ (3 * (max u v + 2) + w)) := by
  let d := max u v + 1
  let R := A + C + 6
  let p : Polynomial ℕ := Polynomial.C R * (Polynomial.X + 1) ^ d
  have hpdeg : p.natDegree ≤ d := by
    have hlin : (Polynomial.X + 1 : Polynomial ℕ).natDegree ≤ 1 := by
      exact (Polynomial.natDegree_add_le _ _).trans (by simp)
    calc
      p.natDegree ≤
        (Polynomial.C R : Polynomial ℕ).natDegree + ((Polynomial.X + 1) ^ d).natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ d := by
        rw [Polynomial.natDegree_C, Nat.zero_add]
        exact Polynomial.natDegree_pow_le.trans
          (by simpa only [Nat.mul_one, Nat.one_mul] using Nat.mul_le_mul_left d hlin)
  obtain ⟨K, hK⟩ := iterationSetup_le_power p hpdeg
  let L := 64 * (k + 3)
  let P := C + 3 + L * (R + A + 1)
  let out := K + L * (R + 3) + B * P + A + 4 + 1
  refine ⟨out, by unfold out; omega, _, M.timedIterate p, ?_⟩
  intro oracle x Y count hy hcount hlen hwidth hstep hstop
  let n := x.length
  let E := (n + 1) ^ d
  let F := (n + 1) ^ (3 * (d + 1) + w)
  have hE : n + 1 ≤ E := by
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (show 1 ≤ d by unfold d; omega)
  have hU : (n + 1) ^ u ≤ E := Nat.pow_le_pow_right (Nat.succ_pos n)
    ((le_max_left _ _).trans (Nat.le_succ _))
  have hV : (n + 1) ^ v ≤ E := Nat.pow_le_pow_right (Nat.succ_pos n)
    ((le_max_right _ _).trans (Nat.le_succ _))
  have hDE : d ≤ 3 * (d + 1) + w := by omega
  have hEF : E ≤ F := Nat.pow_le_pow_right (Nat.succ_pos n) hDE
  have hOne : 1 ≤ E := (Nat.succ_pos n).trans_le hE
  have hp : p.eval n = R * E := by simp [p, E]
  have hpin : n + 4 ≤ p.eval n := by
    rw [hp]
    have h := Nat.mul_le_mul_right E (show 6 ≤ R by unfold R; omega)
    omega
  have htailBound (m : ℕ) (hm : m ≤ A * E) :
      tailBound (k + 2) (p.eval n) m ≤ L * (R + A + 1) * E := by
    have hsum : p.eval n + m + 1 ≤ (R + A + 1) * E := by
      calc
        _ = R * E + m + 1 := by rw [hp]
        _ ≤ R * E + A * E + E := Nat.add_le_add (Nat.add_le_add_left hm _) hOne
        _ = _ := by ring
    exact (iterationTail_linear _ _ _).trans
      ((Nat.mul_le_mul_left L hsum).trans_eq (Nat.mul_assoc L (R + A + 1) E).symm)
  have hBudget : ∀ i < count, ∃ steps, M.PrintsAt oracle (Y i) [] (Y (i + 1)) steps ∧
      max (Y i).length 1 + steps + 2 ≤ p.eval n ∧
      (Y (i + 1)).length + 1 ≤ p.eval n ∧
      steps + 3 + tailBound (k + 2) (p.eval n) (Y (i + 1)).length ≤ P * E := by
    intro i hi
    obtain ⟨t, ht, hr⟩ := hstep i hi
    have hti : t ≤ C * E := ht.trans (Nat.mul_le_mul_left C hV)
    have hi₀ := (hwidth i hi.le).trans (Nat.mul_le_mul_left A hU)
    have hi₁ := (hwidth (i + 1) (Nat.succ_le_of_lt hi)).trans (Nat.mul_le_mul_left A hU)
    have htail := htailBound _ hi₁
    refine ⟨t, hr, ?_, ?_, ?_⟩
    · rw [hp]
      unfold R
      rw [Nat.add_mul, Nat.add_mul]
      omega
    · rw [hp]
      unfold R
      rw [Nat.add_mul, Nat.add_mul]
      omega
    · unfold P
      rw [Nat.add_mul, Nat.add_mul]
      omega
  obtain ⟨t, ht, hr⟩ := M.timedIterate_printsWithin oracle p x Y count (P * E) hy hpin hcount
    hBudget hstop
  have hsetup : setupBound p n ≤ K * F :=
    (hK n).trans (Nat.mul_le_mul_left K (Nat.pow_le_pow_right (Nat.succ_pos n)
      (Nat.le_add_right _ _)))
  have hstart : tailBound (k + 2) (p.eval n) (pair [] x).length ≤ L * (R + 3) * F := by
    have hlen : (pair [] x).length ≤ 2 * E := by
      rw [pair_length]
      change 2 + n ≤ _
      omega
    calc
      _ ≤ L * (p.eval n + (pair [] x).length + 1) := iterationTail_linear _ _ _
      _ ≤ L * (R + 3) * E := by
        have hsum : p.eval n + (pair [] x).length + 1 ≤ (R + 3) * E := by
          calc
            _ = R * E + (pair [] x).length + 1 := by rw [hp]
            _ ≤ R * E + 2 * E + E := Nat.add_le_add (Nat.add_le_add_left hlen _) hOne
            _ = _ := by ring
        exact (Nat.mul_le_mul_left L hsum).trans_eq (Nat.mul_assoc L (R + 3) E).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hEF
  have hbudget : count * (P * E) ≤ (B * P) * F := by
    have hpow : (n + 1) ^ w * E ≤ F := by
      change (n + 1) ^ w * (n + 1) ^ d ≤ (n + 1) ^ (3 * (d + 1) + w)
      rw [← pow_add]
      exact Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    calc
      _ ≤ (B * (n + 1) ^ w) * (P * E) := Nat.mul_le_mul_right _ hlen
      _ = (B * P) * ((n + 1) ^ w * E) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  have hfinish : (Y count).length ≤ A * F :=
    (hwidth count le_rfl).trans (Nat.mul_le_mul_left _ (hU.trans hEF))
  refine ⟨t, ht.trans ?_, hr⟩
  change setupBound p n + tailBound (k + 2) (p.eval n) (pair [] x).length +
    count * (P * E) + (Y count).length + 4 ≤ out * F
  have hF : 1 ≤ F := hOne.trans hEF
  calc
    _ ≤ K * F + L * (R + 3) * F + (B * P) * F + A * F + 4 * F :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add hsetup hstart) hbudget) hfinish)
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left 4 hF)
    _ ≤ _ := by
      have h : (K + L * (R + 3) + B * P + A + 4) * F ≤ out * F := Nat.mul_le_mul_right _
        (by unfold out; omega)
      rw [show K * F + L * (R + 3) * F + (B * P) * F + A * F + 4 * F =
        (K + L * (R + 3) + B * P + A + 4) * F by ring]
      exact h

end StrongHardness
