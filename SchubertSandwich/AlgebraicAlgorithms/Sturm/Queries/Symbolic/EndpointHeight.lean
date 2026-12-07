import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.FrameBounds
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Endpoint
import Mathlib.Data.Nat.Factorial.Basic

/-! # Coefficient height bounds for signed Sturm endpoint tests -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial BigOperators

namespace SymbolicSturmRow

variable {R : Type*} [CommRing R]

/-- Bound the total coefficient weight of the numerator and the weight of the denominator. -/
def FitsWeight (D : MagnitudeMeasure R) (r : SymbolicSturmRow R) (B : ℕ) : Prop :=
  D.polyCoefficients.weight r.numerator ≤ B ∧ D.weight r.denominator ≤ B

/-- A larger magnitude bound also bounds the symbolic row. -/
theorem FitsWeight.mono {D : MagnitudeMeasure R} {r : SymbolicSturmRow R} {B C : ℕ}
    (hr : r.FitsWeight D B) (h : B ≤ C) : r.FitsWeight D C :=
  ⟨hr.1.trans h, hr.2.trans h⟩

/-- Negation preserves the row's coefficient and denominator weight bounds. -/
theorem FitsWeight.neg {D : MagnitudeMeasure R} {r : SymbolicSturmRow R} {B : ℕ}
    (hr : r.FitsWeight D B) : r.neg.FitsWeight D B := by
  refine ⟨?_, hr.2⟩
  change D.polyCoefficients.weight (-r.numerator) ≤ B
  rw [D.polyCoefficients.weight_neg]
  exact hr.1

/-- The coefficient-sign polynomial weighs at most the square of the row weight bound. -/
theorem coefficientSign_weight_le {D : MagnitudeMeasure R} {r : SymbolicSturmRow R} {B : ℕ}
    (hr : r.FitsWeight D B) (i : ℕ) : D.weight (r.coefficientSign i) ≤ B ^ 2 := by
  rw [pow_two]
  exact (D.weight_mul _ _).trans (Nat.mul_le_mul ((D.polyWeight_coeff_le _ _).trans hr.1) hr.2)

/-- Each Sylvester row is bounded by one frame determinant and one finite weighted sum. -/
def sylvesterWeightBound (size B : ℕ) : ℕ :=
  B + size.factorial * B ^ size * (size * B + 1)

/-- A normalized row fits the Sylvester weight budget for its selected order and common input
weight. -/
theorem normalizedAt_fitsWeight {D : MagnitudeMeasure R} {a b : SymbolicSturmRow R} {B : ℕ}
    (hB : 1 ≤ B) (ha : a.FitsWeight D B) (hb : b.FitsWeight D B) (m n j : ℕ) :
    (a.normalizedAt b m n j).FitsWeight D (sylvesterWeightBound (symbolicSturmSize m n j) B) := by
  let s := symbolicSturmSize m n j
  let M := s.factorial * B ^ s
  have hcap : B ≤ sylvesterWeightBound s B := Nat.le_add_right _ _
  have hM : M ≤ M * (s * B + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  unfold normalizedAt
  split
  · have h : (a.normalized m).FitsWeight D B :=
      ⟨ha.1, (D.polyWeight_coeff_le _ _).trans ha.1⟩
    exact h.mono hcap
  · refine ⟨?_, ?_⟩
    · refine (symbolicSturmNumerator_weight_le D _ _ m n j B hB ha.1 hb.1).trans ?_
      change s * (M * B) ≤ B + M * (s * B + 1)
      have he : s * (M * B) = M * (s * B) := by ring
      rw [he]
      exact (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.le_add_left _ _)
    · exact (symbolicSturmDet_weight_le D _ _ m n j B ha.1 hb.1).trans
        (hM.trans (Nat.le_add_left _ _))

/-- A width of one is enough for a constant quotient. Padding the row bounds
also covers the smaller-dividend case. -/
def remainderWeightBound (width B : ℕ) : ℕ :=
  B + (B ^ width * B + (width * (width.factorial * B ^ width)) * B)

/-- The symbolic remainder fits the remainder weight budget at the triangular quotient width. -/
theorem remainder_fitsWeight {D : MagnitudeMeasure R} {a b : SymbolicSturmRow R} {B : ℕ}
    (ha : a.FitsWeight D B) (hb : b.FitsWeight D B) (m n : ℕ) :
    (a.remainder b m n).FitsWeight D (remainderWeightBound (m - n + 1) B) := by
  let width := m - n + 1
  have hcap : B ≤ remainderWeightBound width B := Nat.le_add_right _ _
  unfold remainder
  split
  · exact ha.mono hcap
  · refine ⟨(symbolicSturmRemainder_weight_le D _ _ m n B ha.1 hb.1).trans (Nat.le_add_left _ _),
    ?_⟩
    have hD := (D.weight_mul a.denominator (symbolicSturmDivisor b.numerator m n)).trans
      (Nat.mul_le_mul ha.2 (symbolicSturmDivisor_weight_le D _ m n B hb.1))
    apply hD.trans
    change B * B ^ width ≤ B + (B ^ width * B + (width * (width.factorial * B ^ width)) * B)
    rw [mul_comm B (B ^ width)]
    omega

end SymbolicSturmRow

end PolynomialSystems
