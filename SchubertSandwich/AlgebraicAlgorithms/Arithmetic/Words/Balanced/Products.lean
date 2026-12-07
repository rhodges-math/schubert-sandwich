import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Induction
import Mathlib.Data.Nat.Log

/-! # Pairwise product rounds with indexed reads -/

namespace RelativizedClasses

variable {A : Type*} [Monoid A]

/-- Combine consecutive entries, carrying an unmatched final entry forward. -/
def pairProductRound : List A → List A
  | [] => []
  | [x] => [x]
  | x :: y :: rest => (x * y) :: pairProductRound rest

/-- One product round halves the length, rounding up. -/
theorem pairProductRound_length (xs : List A) :
    (pairProductRound xs).length = (xs.length + 1) / 2 := by
  induction xs using List.twoStepInduction with
  | nil => simp [pairProductRound]
  | singleton _ => simp [pairProductRound]
  | cons_cons x y rest ih _ =>
    simp only [pairProductRound, List.length_cons, ih]
    omega

/-- Pairing changes the evaluation tree and preserves the ordered product. -/
theorem pairProductRound_prod (xs : List A) : (pairProductRound xs).prod = xs.prod := by
  induction xs using List.twoStepInduction with
  | nil => rfl
  | singleton _ => rfl
  | cons_cons x y rest ih _ => simp only [pairProductRound, List.prod_cons, ih, mul_assoc]

/-- Output position i reads input positions 2i and 2i+1 with identity padding. -/
theorem pairProductRound_getD (xs : List A) (i : ℕ) :
    (pairProductRound xs).getD i 1 = xs.getD (2 * i) 1 * xs.getD (2 * i + 1) 1 := by
  induction xs using List.twoStepInduction generalizing i with
  | nil => simp [pairProductRound]
  | singleton x => cases i <;> simp [pairProductRound, Nat.mul_succ, Nat.add_assoc]
  | cons_cons x y rest ih _ =>
    cases i with
    | zero => simp [pairProductRound]
    | succ i =>
      simp only [pairProductRound, List.getD_cons_succ, ih]
      have h0 : 2 * (i + 1) = 2 * i + 1 + 1 := by omega
      rw [h0]
      simp only [List.getD_cons_succ]

/-- Iterate a prescribed number of pairwise product rounds. -/
def pairProductRounds : ℕ → List A → List A
  | 0, xs => xs
  | r + 1, xs => pairProductRounds r (pairProductRound xs)

/-- Every round preserves the original list product. -/
theorem pairProductRounds_prod (r : ℕ) (xs : List A) :
    (pairProductRounds r xs).prod = xs.prod := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih => simp only [pairProductRounds, ih, pairProductRound_prod]

/-- The number of rounds needed to leave at most one entry is logarithmic in the input length. -/
theorem pairProductRounds_length_le_one {r : ℕ} {xs : List A} (h : xs.length ≤ 2 ^ r) :
    (pairProductRounds r xs).length ≤ 1 := by
  induction r generalizing xs with
  | zero => simpa [pairProductRounds] using h
  | succ r ih =>
    apply ih
    rw [pairProductRound_length]
    rw [pow_succ] at h
    omega

/-- After enough rounds, position zero with identity padding gives the full product. -/
theorem pairProductRounds_first_eq_prod {r : ℕ} {xs : List A} (h : xs.length ≤ 2 ^ r) :
    (pairProductRounds r xs).getD 0 1 = xs.prod := by
  have hs := pairProductRounds_length_le_one h
  rw [← pairProductRounds_prod r xs]
  cases he : pairProductRounds r xs with
  | nil => rfl
  | cons a rest =>
    rw [he, List.length_cons] at hs
    have hz : rest.length = 0 := by omega
    simp [List.length_eq_zero_iff.mp hz]

/-- The ceiling base-two logarithm suffices for the pairwise product reduction. -/
theorem pairProductRounds_log_eq_prod (xs : List A) :
    (pairProductRounds (Nat.clog 2 xs.length) xs).getD 0 1 = xs.prod :=
  pairProductRounds_first_eq_prod (Nat.le_pow_clog (by decide) xs.length)

end RelativizedClasses
