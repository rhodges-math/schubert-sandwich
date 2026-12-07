import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.FrameBounds
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Endpoint

/-! # Base-variable degree bounds for the polynomial endpoint tests -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial BigOperators

namespace SymbolicSturmRow

variable {R : Type*} [CommRing R]

/-- Bound both the base-variable degrees of the numerator coefficients and
the shared denominator degree. -/
def FitsDegree (D : DegreeMeasure R) (r : SymbolicSturmRow R) (B : ℕ) : Prop :=
  D.polyCoeffDegree r.numerator ≤ B ∧ D.degree r.denominator ≤ B

/-- A larger coefficient-degree bound also bounds the symbolic row. -/
theorem FitsDegree.mono {D : DegreeMeasure R} {r : SymbolicSturmRow R} {B C : ℕ}
    (hr : r.FitsDegree D B) (h : B ≤ C) : r.FitsDegree D C :=
  ⟨hr.1.trans h, hr.2.trans h⟩

/-- Negation preserves the coefficient-degree bound of a symbolic row. -/
theorem FitsDegree.neg {D : DegreeMeasure R} {r : SymbolicSturmRow R} {B : ℕ}
    (hr : r.FitsDegree D B) : r.neg.FitsDegree D B := by
  refine ⟨?_, hr.2⟩
  change D.polyCoefficients.degree (-r.numerator) ≤ B
  rw [D.polyCoefficients.degree_neg]
  exact hr.1

/-- The coefficient-sign polynomial has degree at most twice the row coefficient-degree bound. -/
theorem coefficientSign_degree_le {D : DegreeMeasure R} {r : SymbolicSturmRow R} {B : ℕ}
    (hr : r.FitsDegree D B) (i : ℕ) : D.degree (r.coefficientSign i) ≤ B + B :=
  (D.degree_mul _ _).trans (Nat.add_le_add ((D.polyCoeff_degree_le _ _).trans hr.1) hr.2)

/-- At a tagged index, normalizing a row multiplies the common degree bound by one plus the
Sylvester order. -/
theorem normalizedAt_fitsDegree {D : DegreeMeasure R} {a b : SymbolicSturmRow R} {B : ℕ}
    (ha : a.FitsDegree D B) (hb : b.FitsDegree D B) (m n j : ℕ) :
    (a.normalizedAt b m n j).FitsDegree D ((symbolicSturmSize m n j + 1) * B) := by
  unfold normalizedAt
  split
  · have h : B ≤ (symbolicSturmSize m n j + 1) * B := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.le_add_left _ _
    have hN : (a.normalized m).FitsDegree D B :=
      ⟨ha.1, (D.polyCoeff_degree_le _ _).trans ha.1⟩
    exact hN.mono h
  · refine ⟨symbolicSturmNumerator_degree_le D _ _ m n j B ha.1 hb.1, ?_⟩
    exact (symbolicSturmDet_degree_le D _ _ m n j B ha.1 hb.1).trans
      (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- The symbolic remainder has coefficient degree bounded by the input degree bound times one plus
the triangular quotient width. -/
theorem remainder_fitsDegree {D : DegreeMeasure R} {a b : SymbolicSturmRow R} {B : ℕ}
    (ha : a.FitsDegree D B) (hb : b.FitsDegree D B) (m n : ℕ) :
    (a.remainder b m n).FitsDegree D ((m - n + 1) * B + B) := by
  unfold remainder
  split
  · exact ha.mono (Nat.le_add_left _ _)
  · refine ⟨symbolicSturmRemainder_degree_le D _ _ m n B ha.1 hb.1, ?_⟩
    apply (D.degree_mul _ _).trans
    rw [Nat.add_comm ((m - n + 1) * B) B]
    exact Nat.add_le_add ha.2 (symbolicSturmDivisor_degree_le D _ m n B hb.1)

/-- At most a fixed-size Sylvester frame and one quotient frame are used
for each local coefficient sign. -/
theorem localLeadingTest_degree_le {D : DegreeMeasure R} {a b : SymbolicSturmRow R} {B : ℕ}
    (ha : a.FitsDegree D B) (hb : b.FitsDegree D B) (m n d : ℕ) (degrees : List ℕ) (i : ℕ)
    (hu : degrees.getD i 0 ≤ d) :
    D.degree (a.localLeadingTest b m n degrees i) ≤ 2 * ((d + 2) * ((m + n + 1) * B)) := by
  let u := degrees.getD i 0
  let v := degrees.getD (i + 1) 0
  let w := degrees.getD (i + 2) 0
  let U := (m + n + 1) * B
  let a' := a.normalizedAt b m n u
  let b' := a.normalizedAt b m n v
  have hsize (j : ℕ) : (symbolicSturmSize m n j + 1) * B ≤ U := by
    unfold U
    apply Nat.mul_le_mul_right
    unfold symbolicSturmSize
    omega
  have hA : a'.FitsDegree D U := (normalizedAt_fitsDegree ha hb m n u).mono (hsize u)
  have hB : b'.FitsDegree D U := (normalizedAt_fitsDegree ha hb m n v).mono (hsize v)
  have hR := remainder_fitsDegree hA.neg hB u v
  have hR' : (a'.neg.remainder b' u v).FitsDegree D ((d + 2) * U) := by
    apply hR.mono
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  change D.degree ((a'.neg.remainder b' u v).coefficientSign w) ≤ _
  rw [Nat.two_mul]
  exact coefficientSign_degree_le hR' w

end SymbolicSturmRow

end PolynomialSystems
