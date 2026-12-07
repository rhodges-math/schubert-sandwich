import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.CenterCheck
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.BandTests

/-! # First accepted rational center and slope band -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial Classical

/-- A center together with an index into the uniformly spaced slope bands. -/
structure RationalNeffSplit where
  /-- Real coordinate of the common triangle vertex. -/
  center : ℚ
  /-- Index of the vacant slope band. -/
  band : ℕ

/-- The common denominator of all slope endpoints at this degree. -/
def neffBandDenominator (degree : ℕ) : ℕ := degree * (2 * degree + 1)

/-- The lower slope of the indexed band. -/
def RationalNeffSplit.low (s : RationalNeffSplit) (degree : ℕ) : ℚ :=
  (s.band : ℚ) / neffBandDenominator degree

/-- The upper slope of the indexed band. -/
def RationalNeffSplit.high (s : RationalNeffSplit) (degree : ℕ) : ℚ :=
  ((s.band : ℚ) + 1) / neffBandDenominator degree

/-- Use the midpoint of the accepted band on the integration contour. -/
def RationalNeffSplit.slope (s : RationalNeffSplit) (degree : ℕ) : ℚ :=
  (s.low degree + s.high degree) / 2

/-- The lower endpoint of the selected band divides its index by the common band denominator. -/
@[simp] theorem RationalNeffSplit.low_cast (s : RationalNeffSplit) (n : ℕ) :
    (s.low n : ℝ) = (s.band : ℝ) / ((n : ℝ) * (2 * n + 1)) := by
  unfold RationalNeffSplit.low neffBandDenominator
  push_cast
  rfl

/-- The upper endpoint uses the next band index with the same denominator. -/
@[simp] theorem RationalNeffSplit.high_cast (s : RationalNeffSplit) (n : ℕ) :
    (s.high n : ℝ) = ((s.band : ℝ) + 1) / ((n : ℝ) * (2 * n + 1)) := by
  unfold RationalNeffSplit.high neffBandDenominator
  push_cast
  rfl

/-- Every listed band has nonnegative lower slope and positive width. -/
theorem RationalNeffSplit.band_order (s : RationalNeffSplit) {n : ℕ} (hn : 0 < n) :
    0 ≤ (s.low n : ℝ) ∧ (s.low n : ℝ) < (s.high n : ℝ) := by
  rw [RationalNeffSplit.low_cast, RationalNeffSplit.high_cast]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hD : (0 : ℝ) < (n : ℝ) * (2 * n + 1) := by positivity
  exact ⟨div_nonneg (Nat.cast_nonneg _) hD.le, div_lt_div_of_pos_right (by linarith) hD⟩

/-- Each listed upper slope is at most the balance-test slope. -/
theorem RationalNeffSplit.high_le (s : RationalNeffSplit) {n : ℕ} (hn : 0 < n)
    (hs : s.band < 2 * n + 1) : (s.high n : ℝ) ≤ (n : ℝ)⁻¹ := by
  rw [RationalNeffSplit.high_cast]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h := (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) * (2 * n + 1))).mpr
    (show (s.band : ℝ) + 1 ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (2 * n + 1)) by
      rw [← mul_assoc, inv_mul_cancel₀ hn'.ne', one_mul]
      exact_mod_cast (show s.band + 1 ≤ 2 * n + 1 by omega))
  exact h

/-- Candidate centers from the real coefficient stream, crossed with every slope band. -/
noncomputable def rationalNeffSplitOptions (p : ℚ[X]) (first last : ℤ) (cap δ : ℚ) :
    List RationalNeffSplit :=
  (rationalNeffSplittingCandidates p first last cap δ).flatMap fun x =>
    (List.range (2 * p.natDegree + 1)).map fun j => ⟨x, j⟩

/-- The finite tests check the real center, ray clearance and both cone counts. -/
noncomputable def rationalNeffSplitPass (p : ℚ[X]) (cap δ R : ℚ) (s : RationalNeffSplit) : Bool :=
  decide (|s.center| < cap) &&
    (rationalCenterClear p s.center δ &&
      rationalSplitBandPass (p.map (algebraMap ℚ GaussianRational))
        s.center R (s.low p.natDegree) (s.high p.natDegree))

/-- The contour center and slope use the first passing pair in the finite list. -/
noncomputable def chooseRationalNeffSplit (p : ℚ[X]) (first last : ℤ) (cap δ R : ℚ) :
    Option RationalNeffSplit :=
  (rationalNeffSplitOptions p first last cap δ).find? (rationalNeffSplitPass p cap δ R)

end PolynomialSystems
