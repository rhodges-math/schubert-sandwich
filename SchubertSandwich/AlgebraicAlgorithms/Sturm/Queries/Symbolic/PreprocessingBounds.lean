import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.TarskiSteps
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.EndpointBounds
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.EndpointHeight

/-! # Bounds under the coefficient operations of Tarski preprocessing -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

namespace SymbolicSturmRow

variable {R : Type*} [CommRing R]

/-- Taking the symbolic derivative preserves the row's coefficient-degree bound. -/
theorem FitsDegree.derivative {D : DegreeMeasure R} {a : SymbolicSturmRow R} {B : ℕ}
    (ha : a.FitsDegree D B) : a.derivative.FitsDegree D B :=
  ⟨(D.polyCoeffDegree_derivative_le _).trans ha.1, ha.2⟩

/-- Multiplying symbolic rows adds their coefficient-degree bounds. -/
theorem FitsDegree.mul {D : DegreeMeasure R} {a b : SymbolicSturmRow R} {A B : ℕ}
    (ha : a.FitsDegree D A) (hb : b.FitsDegree D B) : (a.mul b).FitsDegree D (A + B) :=
  ⟨(D.polyCoefficients.degree_mul _ _).trans (Nat.add_le_add ha.1 hb.1),
    (D.degree_mul _ _).trans (Nat.add_le_add ha.2 hb.2)⟩

/-- The derivative weight is bounded by the original weight times two raised to the numerator
degree. -/
theorem FitsWeight.derivative {D : MagnitudeMeasure R} {a : SymbolicSturmRow R} {B : ℕ}
    (ha : a.FitsWeight D B) : a.derivative.FitsWeight D (2 ^ a.numerator.natDegree * B) := by
  refine ⟨?_, ?_⟩
  · have h := D.polyWeight_hasseDeriv_le a.numerator 1
    rw [hasseDeriv_one] at h
    exact h.trans (Nat.mul_le_mul_left _ ha.1)
  · exact ha.2.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

/-- The product row fits the product of the input weight bounds. -/
theorem FitsWeight.mul {D : MagnitudeMeasure R} {a b : SymbolicSturmRow R} {A B : ℕ}
    (ha : a.FitsWeight D A) (hb : b.FitsWeight D B) : (a.mul b).FitsWeight D (A * B) :=
  ⟨(D.polyCoefficients.weight_mul _ _).trans (Nat.mul_le_mul ha.1 hb.1),
    (D.weight_mul _ _).trans (Nat.mul_le_mul ha.2 hb.2)⟩

/-- The symbolic quotient fits the input coefficient-degree bound times one plus the triangular
matrix width. -/
theorem quotient_fitsDegree {D : DegreeMeasure R} {a b : SymbolicSturmRow R} {B : ℕ}
    (ha : a.FitsDegree D B) (hb : b.FitsDegree D B) (m n : ℕ) :
    (a.quotient b m n).FitsDegree D (B + (m - n + 1) * B) :=
  ⟨(D.polyCoefficients.degree_mul _ _).trans (Nat.add_le_add
    ((D.polyCoeffDegree_const_le _).trans hb.2)
    (symbolicSturmQuotient_degree_le D _ _ m n B ha.1 hb.1)),
    (D.degree_mul _ _).trans
      (Nat.add_le_add ha.2 (symbolicSturmDivisor_degree_le D _ m n B hb.1))⟩

/-- The quotient weight is bounded using the larger of the Cramer numerator and divisor bounds at
the triangular width. -/
theorem quotient_fitsWeight {D : MagnitudeMeasure R} {a b : SymbolicSturmRow R} {B : ℕ}
    (ha : a.FitsWeight D B) (hb : b.FitsWeight D B) (m n : ℕ) :
    let w := m - n + 1
    (a.quotient b m n).FitsWeight D (B * max (w * (w.factorial * B ^ w)) (B ^ w)) := by
  intro w
  refine ⟨?_, ?_⟩
  · apply (D.polyCoefficients.weight_mul _ _).trans
    exact Nat.mul_le_mul ((D.polyWeight_C _).le.trans hb.2)
      ((symbolicSturmQuotient_weight_le D _ _ m n B ha.1 hb.1).trans (le_max_left _ _))
  · exact (D.weight_mul _ _).trans (Nat.mul_le_mul ha.2
      ((symbolicSturmDivisor_weight_le D _ m n B hb.1).trans (le_max_right _ _)))

/-- The removal stage uses a Sylvester bound once and a triangular bound once. -/
theorem removeCommon_fitsDegree {D : DegreeMeasure R} {a b : SymbolicSturmRow R} {B : ℕ}
    (ha : a.FitsDegree D B) (hb : b.FitsDegree D B) (m n j : ℕ) :
    let A := (symbolicSturmSize m n j + 1) * B
    (a.removeCommon b m n j).FitsDegree D (A + (m - j + 1) * A) := by
  intro A
  have hA : B ≤ A := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact quotient_fitsDegree (ha.mono hA) (normalizedAt_fitsDegree ha hb m n j) m j

end SymbolicSturmRow

end PolynomialSystems
