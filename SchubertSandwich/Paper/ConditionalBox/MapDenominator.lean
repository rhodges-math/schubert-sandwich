import SchubertSandwich.Paper.ConditionalBox.NumeratorIncidence
import SchubertSandwich.Paper.ConditionalBox.TargetNumerators

/-! # A common polynomial denominator for the signed box map -/

namespace Sandwich

open MvPolynomial Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- Every signed box coordinate has a numerator of degree at most twice
the full box dimension over the same product of positive quadratics. -/
theorem targetBox_commonDenominator {n : ℕ} (negative : Fin d[n] → Bool)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v) :
    ∃ p : Fin d[n] → MvPolynomial (Fin d[n]) ℝ,
      (∀ i, (p i).totalDegree ≤ 2 * d[n]) ∧
      slabBoxRationalMap p = targetBoxMap negative u v w bal := by
  obtain ⟨A, B⟩ := targetBoxMatrixNumerators negative u v w bal
  exact ⟨boxTargetNumerators A B, boxTargetNumerators_degree A B, boxTargetNumerators_map A B⟩

end Sandwich
