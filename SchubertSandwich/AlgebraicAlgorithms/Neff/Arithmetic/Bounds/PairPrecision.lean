
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.CoordinateRecovery

/-! # A dyadic guard precision for pairing root coordinates -/

namespace PolynomialSystems

/-- Extra precision for pairing the coordinate lists and rounding a recovered root. -/
def coordinateGuardPrecision (degree coefficientBits separationBits requested : ℕ) : ℕ :=
  (degree + 1) * (separationBits + coefficientBits + 5) + requested

/-- A polynomial guard precision suffices for the exact pair test and the
half-tolerance needed before rounding a complex root. -/
theorem coordinateGuardPrecision_spec (degree coefficientBits separationBits requested : ℕ)
    (leadingNorm : ℝ)
    (hnorm : leadingNorm ≤ (2 : ℝ) ^ coefficientBits) :
    let d := 1 / (2 : ℝ) ^ separationBits
    let B := (2 : ℝ) ^ (coefficientBits + 1)
    let ε := 1 / (2 : ℝ) ^ coordinateGuardPrecision degree coefficientBits separationBits requested
    ε ≤ d / 2 ∧
      leadingNorm * (2 * ε * (2 * B + 2 * ε) ^ (degree - 1)) < (d / 2) ^ degree ∧
      2 * ε ≤ 1 / (2 : ℝ) ^ (requested + 1) := by
  let v := coordinateGuardPrecision degree coefficientBits separationBits requested
  let D := (2 : ℝ) ^ v
  let d := 1 / (2 : ℝ) ^ separationBits
  let B := (2 : ℝ) ^ (coefficientBits + 1)
  let ε := 1 / D
  have hD : 0 < D := by dsimp [D]; positivity
  have hε : 0 ≤ ε := by positivity
  have hsep : separationBits + 1 ≤ v := by dsimp [v, coordinateGuardPrecision]; nlinarith
  have hreq : requested + 2 ≤ v := by dsimp [v, coordinateGuardPrecision]; nlinarith
  have hdDiv : d / 2 = 1 / (2 : ℝ) ^ (separationBits + 1) := by
    dsimp [d]
    rw [pow_succ, div_div]
  have htwo : 2 * ε ≤ 1 / (2 : ℝ) ^ (requested + 1) := by
    change 2 * (1 / (2 : ℝ) ^ v) ≤ _
    have h := one_div_le_one_div_of_le
      (show 0 < (2 : ℝ) ^ (requested + 2) by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hreq)
    refine (mul_le_mul_of_nonneg_left h zero_le_two).trans ?_
    rw [show requested + 2 = (requested + 1) + 1 by omega, pow_succ (2 : ℝ)]
    have hp : (2 : ℝ) ^ (requested + 1) ≠ 0 := by positivity
    field_simp [hp]
    exact le_rfl
  have htwo1 : 2 * ε ≤ 1 := htwo.trans (div_le_one (by positivity) |>.mpr (one_le_pow₀
    (by norm_num)))
  change ε ≤ d / 2 ∧ _ ∧ _
  refine ⟨?_, ?_, htwo⟩
  · rw [hdDiv]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hsep)
  · have hB : 2 * B + 2 * ε ≤ (2 : ℝ) ^ (coefficientBits + 3) := by
      dsimp [B]
      rw [show coefficientBits + 3 = coefficientBits + 1 + 2 by omega,
        pow_add (2 : ℝ) (coefficientBits + 1) 2]
      have hp : 1 ≤ (2 : ℝ) ^ (coefficientBits + 1) := one_le_pow₀ (by norm_num)
      norm_num
      linarith
    have hpow : (2 * B + 2 * ε) ^ (degree - 1) ≤ (2 : ℝ) ^ ((coefficientBits + 3) * degree) := by
      have hnonneg : 0 ≤ 2 * B + 2 * ε := by dsimp [B]; positivity
      rw [pow_mul]
      exact (pow_le_pow_left₀ hnonneg hB _).trans (pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
        (Nat.sub_le _ _))
    have hn : leadingNorm * (2 * ε * (2 * B + 2 * ε) ^ (degree - 1)) ≤
        (2 : ℝ) ^ (coefficientBits + 1 + (coefficientBits + 3) * degree) / D := by
      let M := (2 : ℝ) ^ coefficientBits
      let A := (2 : ℝ) ^ ((coefficientBits + 3) * degree)
      calc
        _ ≤ M * (2 * ε * A) :=
          mul_le_mul hnorm (mul_le_mul_of_nonneg_left hpow (by positivity)) (by
            have hBn : 0 ≤ B := by dsimp [B]; positivity
            positivity) (by dsimp [M]; positivity)
        _ = _ := by
          dsimp [M, A, ε]
          rw [pow_add _ (coefficientBits + 1), pow_succ (2 : ℝ) coefficientBits]
          ring
    refine hn.trans_lt ?_
    rw [hdDiv, div_pow, one_pow]
    apply (div_lt_div_iff₀ hD (by positivity)).2
    rw [one_mul, ← pow_mul, ← pow_add]
    dsimp [D]
    apply pow_lt_pow_right₀ (show (1 : ℝ) < 2 by norm_num)
    dsimp [v, coordinateGuardPrecision]
    nlinarith

end PolynomialSystems
