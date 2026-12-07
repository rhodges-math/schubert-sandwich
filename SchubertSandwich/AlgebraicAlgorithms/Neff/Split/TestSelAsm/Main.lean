import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelAsm.Correct

/-! # Tests selection, assembly: `NeffSelectionTests` from the candidate and pass gadgets -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

/-- The overflow budget of the selection schedule. -/
def selBudget (cbits pbits : ℕ → ℕ → ℕ → ℕ → ℕ) (d r c w : ℕ) : ℕ :=
  cbits d r c w + pbits d r c w + 2 * d + 1

private theorem pow_mono_base {X a b : ℕ} (hX : 1 ≤ X) (h : a ≤ b) : X ^ a ≤ X ^ b :=
  Nat.pow_le_pow_right hX h

/-- The candidate bank and pass tests together give the uniform split-selection computation. -/
theorem neffSelectionTests_of_gadgets {cand pass : ℕ → ℕ → ℕ → ℕ → LayerSchedule}
    {slots : (q : ℕ) → ℚ[X] → ℕ → ℕ → Fin (2 ^ candSlotBits q) → Option ℤ}
    {cbits pbits : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hC : CandGadget cand slots cbits) (hP : PassGadget pass pbits) : NeffSelectionTests := by
  obtain ⟨Cc, kc, hcp⟩ := hC.bits_poly
  obtain ⟨Cp, kp, hpp⟩ := hP.bits_poly
  refine ⟨selSchedule cand pass, selBudget cbits pbits, fun _ r c => r + c + 4,
    Cc + Cp + 4, kc + kp + 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro q d r c hq hd hr hc
    exact selSchedule_directory (fun hq hd hr hc => hC.directory hq hd hr hc)
      (fun hq hd hr hc => hP.directory hq hd hr hc) hq hd hr hc
  · intro q d r c hq hd hr hc
    exact selSchedule_depth_unary (hC.depth hq hd hr hc) (hP.depth hq hd hr hc) hq
  · intro d r c w
    unfold selBudget
    have hX : 1 ≤ d + r + c + w + 2 := by omega
    have e1 := hcp d r c w
    have e2 := hpp d r c w
    have f1 : (d + r + c + w + 2) ^ kc ≤ (d + r + c + w + 2) ^ (kc + kp + 1) :=
      pow_mono_base hX (by omega)
    have f2 : (d + r + c + w + 2) ^ kp ≤ (d + r + c + w + 2) ^ (kc + kp + 1) :=
      pow_mono_base hX (by omega)
    have f3 : (d + r + c + w + 2) ^ 1 ≤ (d + r + c + w + 2) ^ (kc + kp + 1) :=
      pow_mono_base hX (by omega)
    rw [pow_one] at f3
    have g1 := Nat.mul_le_mul_left Cc f1
    have g2 := Nat.mul_le_mul_left Cp f2
    rw [Nat.add_mul, Nat.add_mul]
    omega
  · intro d r c
    have hX : 1 ≤ d + r + c + 2 := by omega
    have f3 : (d + r + c + 2) ^ 1 ≤ (d + r + c + 2) ^ (kc + kp + 1) :=
      pow_mono_base hX (by omega)
    rw [pow_one] at f3
    show r + c + 4 ≤ _
    rw [Nat.add_mul]
    omega
  · intro q d r c
    refine ⟨rfl, ?_, ?_⟩
    · have h : (selSchedule cand pass q d r c).resultCount = selRecordWidth q + 1 := rfl
      rw [h]
      unfold neffSelectionWidth selRecordWidth
      omega
    · intro b rec P w hr hc h2 hd hv hn hf hbud
      unfold selBudget at hbud
      exact selSchedule_correct (w := w) hC hP hr hc h2 hd hv hn hf (by omega) (by omega)
        (by omega) rfl

end RelativizedClasses
