import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelLine.Dir

/-! # Tests selection: the line gadgets from the Sturm core

`lineGadgets_of_core`: from an integer Sturm core with a polynomial budget, the segment test
`lineAvoidSchedule core` and the contour variation words `lineVariationSchedule core` satisfy the
`LineGadgets` contract with the word budget `lineTestBits budget`. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-! ## The word budget -/

/-- Coefficient width of the gcd representative of the side pair. -/
def lineGcdBits (degree pBits endBits : ℕ) : ℕ :=
  remainderNumeratorBits (2 * degree) (lineCoeffBits degree pBits endBits)

/-- Coefficient width of the gcd representative and of its derivative. -/
def lineDerivBits (degree pBits endBits : ℕ) : ℕ :=
  lineGcdBits degree pBits endBits + (degree + 1) * (degree + 1)

/-- The word width needed by the line gadgets (strict bound `< 2 ^ q`). -/
def lineTestBits (budget : ℕ → ℕ → ℕ) (degree pBits endBits : ℕ) : ℕ :=
  budget degree (lineCoeffBits degree pBits endBits) + budget degree (lineDerivBits degree
    pBits endBits) +
    2 * (remainderDeterminantBits (2 * degree) (lineCoeffBits degree pBits endBits) +
      lineDerivBits degree pBits endBits + degree) + 8

/-- What the word budget gives. -/
structure LineBudgetFacts (budget : ℕ → ℕ → ℕ) (q degree pBits endBits : ℕ) : Prop where
  q3 : 3 ≤ q
  half : degree < taylorBankHalf q
  q1 : q + 1 < 2 ^ q
  coeff : lineCoeffBits degree pBits endBits + q + 1 < 2 ^ q
  coeff1 : lineCoeffBits degree pBits endBits + 1 < 2 ^ q
  det : remainderDeterminantBits (2 * degree) (lineCoeffBits degree pBits endBits) + 1 < 2 ^ q
  gcd : lineGcdBits degree pBits endBits + q + 1 < 2 ^ q
  bud1 : budget degree (lineCoeffBits degree pBits endBits) < 2 ^ q
  bud3 : budget degree (lineDerivBits degree pBits endBits) < 2 ^ q

/-- The common line-test bit bound supplies each required stage and signed-word capacity
inequality. -/
theorem lineBudgetFacts {budget : ℕ → ℕ → ℕ} {q degree pBits endBits : ℕ}
    (h : lineTestBits budget degree pBits endBits < 2 ^ q) :
    LineBudgetFacts budget q degree pBits endBits := by
  unfold lineTestBits at h
  have h12 : lineCoeffBits degree pBits endBits ≤ lineGcdBits degree pBits endBits := by
    unfold lineGcdBits remainderNumeratorBits; omega
  have h23 : lineGcdBits degree pBits endBits ≤ lineDerivBits degree pBits endBits := by
    unfold lineDerivBits; omega
  have hq3 : 3 ≤ q := by
    by_contra hq
    have : 2 ^ q ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hsplit : 2 ^ q = 2 * 2 ^ (q - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hqle : q ≤ 2 ^ (q - 1) := by
    have := Nat.lt_two_pow_self (n := q - 1); omega
  have hhalf : taylorBankHalf q = 2 ^ (q - 1) := rfl
  exact {
    q3 := hq3
    half := by rw [hhalf]; omega
    q1 := by
      have : 2 ≤ 2 ^ (q - 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (q - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    coeff := by omega
    coeff1 := by omega
    det := by omega
    gcd := by omega
    bud1 := by omega
    bud3 := by omega }

/-- The word budget is polynomial. -/
theorem lineTestBits_poly {budget : ℕ → ℕ → ℕ} {C k : ℕ}
    (hb : ∀ s b, budget s b ≤ C * (s + b + 2) ^ k) :
    ∃ C' k' : ℕ, ∀ degree pBits endBits,
      lineTestBits budget degree pBits endBits ≤ C' * (degree + pBits + endBits + 2) ^ k' := by
  refine ⟨2 * C * 26 ^ k + 92, 3 * k + 3, fun d p e => ?_⟩
  set S := d + p + e + 2 with hSdef
  have hS1 : 1 ≤ S := by omega
  have hS2 : S ≤ S ^ 2 := by nlinarith
  have hS23 : S ^ 2 ≤ S ^ 3 := by nlinarith
  have hB1 : lineCoeffBits d p e ≤ 6 * S ^ 2 := by
    unfold lineCoeffBits
    nlinarith
  have hdet : remainderDeterminantBits (2 * d) (lineCoeffBits d p e) ≤ 16 * S ^ 3 := by
    unfold remainderDeterminantBits
    have h1 : 2 * d + lineCoeffBits d p e ≤ 2 * S + 6 * S ^ 2 := by omega
    have h2 : 2 * d ≤ 2 * S := by omega
    calc (2 * d + lineCoeffBits d p e) * (2 * d) ≤ (2 * S + 6 * S ^ 2) * (2 * S) :=
          Nat.mul_le_mul h1 h2
      _ = 4 * S ^ 2 + 12 * S ^ 3 := by ring
      _ ≤ 16 * S ^ 3 := by omega
  have hB3 : lineDerivBits d p e ≤ 25 * S ^ 3 := by
    unfold lineDerivBits lineGcdBits remainderNumeratorBits
    have : (d + 1) * (d + 1) ≤ S ^ 2 := by nlinarith
    omega
  have hpow : ∀ {a b : ℕ}, a ≤ b → a ^ k ≤ b ^ k := fun h => Nat.pow_le_pow_left h k
  have hbud1 : budget d (lineCoeffBits d p e) ≤ C * (26 ^ k * S ^ (3 * k)) := by
    refine (hb _ _).trans (Nat.mul_le_mul_left _ ?_)
    rw [pow_mul, ← mul_pow]
    exact hpow (by omega)
  have hbud3 : budget d (lineDerivBits d p e) ≤ C * (26 ^ k * S ^ (3 * k)) := by
    refine (hb _ _).trans (Nat.mul_le_mul_left _ ?_)
    rw [pow_mul, ← mul_pow]
    exact hpow (by omega)
  have hk1 : S ^ (3 * k) ≤ S ^ (3 * k + 3) := Nat.pow_le_pow_right hS1 (by omega)
  have hk2 : S ^ 3 ≤ S ^ (3 * k + 3) := Nat.pow_le_pow_right hS1 (by omega)
  unfold lineTestBits
  have hlast : 2 * (remainderDeterminantBits (2 * d) (lineCoeffBits d p e) + lineDerivBits
    d p e + d) + 8 ≤
      92 * S ^ 3 := by
    have : d ≤ S ^ 3 := by omega
    omega
  calc _ ≤ C * (26 ^ k * S ^ (3 * k)) + C * (26 ^ k * S ^ (3 * k)) + 92 * S ^ 3 := by omega
    _ = 2 * C * 26 ^ k * S ^ (3 * k) + 92 * S ^ 3 := by ring
    _ ≤ 2 * C * 26 ^ k * S ^ (3 * k + 3) + 92 * S ^ (3 * k + 3) := by
        gcongr
    _ = (2 * C * 26 ^ k + 92) * S ^ (3 * k + 3) := by ring

/-! ## The gadgets -/

/-- A polynomially bounded uniform Sturm core gives both contour line tests and their resource
bounds. -/
theorem lineGadgets_of_core {core : ℕ → ℕ → LayerSchedule} {budget : ℕ → ℕ → ℕ} {C k : ℕ}
    (hcore : IntegerSturmUnitSchedule core budget) (hb : ∀ s b, budget s b ≤ C * (s + b + 2) ^ k) :
    LineGadgets (lineAvoidSchedule core) (lineVariationSchedule core) (lineTestBits budget) where
  avoid_literal _ _ := rfl
  variation_literal _ _ := rfl
  avoid_result _ _ := le_rfl
  variation_result _ _ := le_rfl
  avoid_directory hq hd := lineAvoidScheduleDirectory hcore hq hd
  variation_directory hq hd := lineVariationScheduleDirectory hcore hq hd
  avoid_depth hq hd := lineAvoidScheduleDepth_unary hcore hq hd
  variation_depth hq hd := lineVariationScheduleDepth_unary hcore hq hd
  bits_poly := lineTestBits_poly hb
  avoid_eval := by
    intro q degree pBits endBits hbits p a b hp hpf ha hb'
    have F := lineBudgetFacts hbits
    exact lineAvoidSchedule_eval hcore F.q3 F.half F.q1 F.det F.coeff1 F.gcd F.bud3 p a b hp
      (integerContourLine_component_bound hpf ha hb' false) (integerContourLine_component_bound
        hpf ha hb' true)
  variation_eval := by
    intro q degree pBits endBits hbits p a b hp hpf ha hb' t bit
    have F := lineBudgetFacts hbits
    exact lineVariationSchedule_eval hcore F.q3 F.half F.coeff F.bud1 p a b hp
      (integerContourLine_component_bound hpf ha hb' false) (integerContourLine_component_bound
        hpf ha hb' true)
      t bit

end RelativizedClasses
