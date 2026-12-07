import SchubertSandwich.LinearProgramming.Words.Quotient

/-!
# Truncated and Euclidean remainders of words

Truncated remainders are obtained from division and multiplication. Correcting a negative
truncated remainder computes Euclidean remainder for a positive divisor.
-/

namespace LinearProgramming

open Complexity

variable {W : List Bool → ℕ} {v w : List Bool → ℤ}

/-- The truncated remainder is computed from the same signed division program. -/
theorem WordFn.tmod (hv : WordFn W v) (hw : WordFn W w) (hvf : ∀ z, Fits (W z) (v z))
    (hwf : ∀ z, Fits (W z) (w z)) (hw0 : ∀ z, w z ≠ 0) :
    WordFn W fun z => (v z).tmod (w z) :=
  (hv.sub (hw.mul (hv.tdiv hw hvf hwf hw0))).of_eq fun _ => (Int.tmod_def _ _).symm

private theorem abs_tmod_le_abs (a b : ℤ) : |a.tmod b| ≤ |a| := by
  have h : (a.tmod b).natAbs ≤ a.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_le _ _
  calc
    _ = ((a.tmod b).natAbs : ℤ) := (Int.natCast_natAbs _).symm
    _ ≤ (a.natAbs : ℤ) := Int.ofNat_le.mpr h
    _ = _ := Int.natCast_natAbs _

/-- A truncated remainder fits whenever its dividend fits. -/
theorem fits_tmod {a b : ℤ} {W : ℕ} (ha : Fits W a) : Fits W (a.tmod b) :=
  (abs_tmod_le_abs a b).trans_lt ha

private theorem emod_positive_program (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (if a.tmod b < 0 then a.tmod b + b else a.tmod b) = a % b := by
  have hr := Int.tmod_eq_emod (a := a) (b := b)
  by_cases hc : 0 ≤ a ∨ b ∣ a
  · simp only [ite_eq_left hc, Nat.cast_zero, sub_zero] at hr
    have hnonneg : 0 ≤ a.tmod b := by
      rw [hr]
      exact Int.emod_nonneg _ (ne_of_gt hb)
    rw [ite_eq_right (not_lt_of_ge hnonneg), hr]
  · simp only [ite_eq_right hc, Int.natCast_natAbs, abs_of_nonneg hb.le] at hr
    have hnegative : a.tmod b < 0 := by
      rw [hr]
      exact sub_neg.mpr (Int.emod_lt_of_pos _ hb)
    rw [ite_eq_left hnegative, hr]
    omega

/-- Euclidean remainder by a positive fitting divisor is polynomial-time on signed words. -/
theorem WordFn.emod_of_pos (hv : WordFn W v) (hw : WordFn W w)
    (hvf : ∀ z, Fits (W z) (v z)) (hwf : ∀ z, Fits (W z) (w z))
    (hpos : ∀ z, 0 < w z) : WordFn W fun z => v z % w z := by
  have hr := hv.tmod hw hvf hwf (fun z => ne_of_gt (hpos z))
  have hnegative := FPPred.neg_of_wordFn hr (fun z => fits_tmod (hvf z))
  exact (WordFn.ite hnegative (hr.add hw) hr).of_eq fun z => emod_positive_program _ (hpos z)

end LinearProgramming
