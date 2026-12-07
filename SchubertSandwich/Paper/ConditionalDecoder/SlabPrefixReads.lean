import SchubertSandwich.Paper.ConditionalDecoder.ShiftedSlabAtoms

/-! # Earlier table reads for prefix coefficient bits -/

noncomputable section

namespace Sandwich

open MvPolynomial

/-- A prefix bit address is strictly before the current one-based position. -/
theorem targetPrefixAddress_before {d L : ℕ} (b : ℕ) (i : Fin d) (s j : ℕ) (r : Fin L)
    (h : targetPrefixAddress b i s j = some r) : r.val + 1 < s := by
  unfold targetPrefixAddress at h
  dsimp only at h
  split at h
  · rename_i h₀
    have he : (d * L - j / b) / targetCoordinateNumber i - 1 = r.val :=
      congrArg (fun r : Fin L => r.val) (Option.some.inj h)
    omega
  · cases h

/-- The cleared center is positive exactly when some earlier digit is one. -/
theorem slabClearedCenter_pos_iff {d L : ℕ} (b : ℕ) (i : Fin d) (s : ℕ) (a : Fin L → Bool) :
    0 < slabClearedCenter b i s a ↔ ∃ r : Fin L, r.val + 1 < s ∧ a r = true := by
  unfold slabClearedCenter shiftedDyadicNumerator
  rw [Nat.shiftLeft_eq]
  let K := b * (slabShiftBudget d L - d * L)
  have hp : 0 < (2 : ℕ) ^ K := by positivity
  have hmul (x : ℕ) : 0 < x * 2 ^ K ↔ 0 < x := by
    constructor
    · intro h
      by_contra hn
      have he : x = 0 := by omega
      simp [he] at h
    · exact fun h => Nat.mul_pos h hp
  rw [hmul]
  unfold targetPrefixNumerator
  rw [Finset.sum_pos_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, hr, _⟩
    exact ⟨r, hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨r, hr, by positivity⟩

variable {ι : Type*} [Fintype ι] {d L : ℕ} (p : TargetRationalProgram ι)

local notation "K" => Fintype.card (TargetSlabWires (d := d) p)

end Sandwich
