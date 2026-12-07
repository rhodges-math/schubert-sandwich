import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.PreprocessingBounds
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds

/-! # Degree and height growth at the intermediate Sturm rows -/

namespace PolynomialSystems

open Polynomial SymbolicSturmRow
open scoped Polynomial

/-- A single factor for tagged Sylvester and triangular frame sizes. -/
abbrev sturmColumnFrameScale (cap : ℕ) : ℕ := 8 * (cap + 2)

private theorem sturmFrameExponent_le {E s T : ℕ} (hE : 1 ≤ E) (hs : s + 2 ≤ T) :
    s * s + E * s + (s + 1 + E) + 1 ≤ E * T ^ 2 := by
  have h := Nat.le_mul_of_pos_left (s * s + s + 2) hE
  calc
    _ ≤ E * (s * s + s + 2) + E * (s + 1) := by
      rw [Nat.mul_add E s 1, Nat.mul_one]
      omega
    _ = E * ((s * s + s + 2) + (s + 1)) := by
      rw [Nat.mul_add E (s * s + s + 2) (s + 1)]
    _ ≤ E * (s + 2) ^ 2 := Nat.mul_le_mul_left _ (by
      rw [pow_two, Nat.add_mul, Nat.mul_add s s 2, Nat.mul_add 2 s 2]
      omega)
    _ ≤ E * T ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)

private theorem sturmFrameWeight_bounds {E s T : ℕ} (hE : 1 ≤ E) (hs : s + 2 ≤ T) :
    let B := 2 ^ E
    WithinExponent (E * T ^ 2) (sylvesterWeightBound s B) ∧
    WithinExponent (E * T ^ 2) (B * max (s * (s.factorial * B ^ s)) (B ^ s)) ∧
    WithinExponent (E * T ^ 2) (remainderWeightBound s B) := by
  intro B
  let F := s.factorial * B ^ s
  have hB : WithinExponent E B := le_rfl
  have hF := (WithinExponent.self s).factorial.mul (hB.pow s)
  have h := hB.add (hF.mul ((WithinExponent.self (s + 1)).mul hB))
  have hBound : WithinExponent (E * T ^ 2) (B + F * ((s + 1) * B)) := by
    apply h.mono
    rw [max_eq_right (by omega : E ≤ s * s + E * s + (s + 1 + E))]
    exact sturmFrameExponent_le hE hs
  have hPow : B ^ s ≤ F := Nat.le_mul_of_pos_left _ (Nat.factorial_pos _)
  refine ⟨hBound.narrow ?_, hBound.narrow ?_, hBound.narrow ?_⟩
  · apply Nat.add_le_add_left
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (Nat.two_pow_pos _) _
  · have hM : max (s * F) (B ^ s) ≤ F * (s + 1) := by
      apply max_le
      · rw [Nat.mul_comm s F]
        exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      · exact hPow.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    calc
      _ ≤ B * (F * (s + 1)) := Nat.mul_le_mul_left _ hM
      _ = F * ((s + 1) * B) := by ring
      _ ≤ _ := Nat.le_add_left _ _
  · apply Nat.add_le_add_left
    calc
      _ ≤ F * B + (s * F) * B := Nat.add_le_add_right (Nat.mul_le_mul_right _ hPow) _
      _ = _ := by ring

/-- Bounds on the degree in the current variable, the degrees of the earlier
variables, and the logarithmic coefficient weight. -/
structure SturmRowBounds {R : Type*} [CommRing R] (D : DegreeMeasure R) (M : MagnitudeMeasure R)
    (r : SymbolicSturmRow R) (u B W : ℕ) : Prop where
  univariate : r.numerator.natDegree ≤ u
  baseDegree : r.FitsDegree D B
  weight : r.FitsWeight M (2 ^ W)

namespace SturmRowBounds

variable {R : Type*} [CommRing R] {D : DegreeMeasure R} {M : MagnitudeMeasure R}
variable {r a b : SymbolicSturmRow R} {u v B C W V : ℕ}

/-- Increasing the three degree and weight bounds preserves the row estimate. -/
theorem mono (h : SturmRowBounds D M r u B W) (hu : u ≤ v) (hB : B ≤ C) (hW : W ≤ V) :
    SturmRowBounds D M r v C V :=
  ⟨h.univariate.trans hu, h.baseDegree.mono hB, h.weight.mono (Nat.pow_le_pow_right (by decide) hW)⟩

/-- A polynomial embedded as a symbolic row inherits its degree and coefficient weight bounds. -/
theorem ofPolynomial {p : R[X]} (hu : p.natDegree ≤ u)
    (hB : D.polyCoeffDegree p ≤ B) (hW : M.polyCoefficients.weight p ≤ 2 ^ W) :
    SturmRowBounds D M (SymbolicSturmRow.ofPolynomial p) u B W :=
  ⟨hu, ⟨hB, by change D.degree 1 ≤ B; rw [D.degree_one]; exact Nat.zero_le _⟩,
    ⟨hW, by change M.weight 1 ≤ _; rw [M.weight_one]; exact Nat.two_pow_pos _⟩⟩

/-- Taking a row derivative preserves its degree bounds and adds at most the univariate degree bound
to its weight exponent. -/
theorem derivative (h : SturmRowBounds D M r u B W) :
    SturmRowBounds D M r.derivative u B (u + W) := by
  constructor
  · exact ((natDegree_derivative_le _).trans (Nat.sub_le _ _)).trans h.univariate
  · exact h.baseDegree.derivative
  · apply h.weight.derivative.mono
    rw [pow_add]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h.univariate)

/-- Multiplying two symbolic rows adds their univariate degrees, coefficient degrees and weight
exponents. -/
theorem mul (ha : SturmRowBounds D M a u B W) (hb : SturmRowBounds D M b v C V) :
    SturmRowBounds D M (a.mul b) (u + v) (B + C) (W + V) := by
  refine ⟨natDegree_mul_le.trans (Nat.add_le_add ha.univariate hb.univariate), ha.baseDegree.mul
    hb.baseDegree, ?_⟩
  rw [pow_add]
  exact ha.weight.mul hb.weight

/-- Negating a symbolic row preserves all three bounds. -/
theorem neg (h : SturmRowBounds D M r u B W) : SturmRowBounds D M r.neg u B W := by
  refine ⟨?_, h.baseDegree.neg, h.weight.neg⟩
  change (-r.numerator).natDegree ≤ u
  simpa only [natDegree_neg] using h.univariate

private theorem sturmSize_le {cap : ℕ} (m n j : Fin cap) : symbolicSturmSize m.val n.val j.val
    ≤ 2 * cap := by
  unfold symbolicSturmSize
  have hm := m.isLt
  have hn := n.isLt
  omega

/-- The normalized row adds at most twice the cap to its univariate degree and satisfies the scaled
degree and weight bounds. -/
theorem normalizedAt {cap : ℕ} (ha : SturmRowBounds D M a u B W) (hb : SturmRowBounds D M b u B W)
    (hW : 1 ≤ W) (m n j : Fin cap) :
    SturmRowBounds D M (a.normalizedAt b m.val n.val j.val) (u + 2 * cap)
      (sturmColumnFrameScale cap * B) (W * sturmColumnFrameScale cap ^ 2) := by
  have hs := sturmSize_le m n j
  have hScale : symbolicSturmSize m.val n.val j.val + 2 ≤ sturmColumnFrameScale cap := by
    unfold sturmColumnFrameScale
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold SymbolicSturmRow.normalizedAt
    split
    · exact ha.univariate.trans (Nat.le_add_right _ _)
    · exact (natDegree_symbolicSturmNumerator_le _ _ _ _ _).trans (by
        rw [Nat.add_comm u]
        exact Nat.add_le_add hs (max_le ha.univariate hb.univariate))
  · exact (normalizedAt_fitsDegree ha.baseDegree hb.baseDegree _ _ _).mono
      (Nat.mul_le_mul_right _ (by omega))
  · exact (normalizedAt_fitsWeight (Nat.two_pow_pos _) ha.weight hb.weight _ _ _).mono
      (sturmFrameWeight_bounds hW hScale).1

/-- The quotient numerator has degree at most the cap and satisfies the scaled coefficient
bounds. -/
theorem quotient {cap : ℕ} (ha : SturmRowBounds D M a u B W) (hb : SturmRowBounds D M b v B W)
    (hW : 1 ≤ W) (m n : Fin cap) :
    SturmRowBounds D M (a.quotient b m.val n.val) cap
      (sturmColumnFrameScale cap * B) (W * sturmColumnFrameScale cap ^ 2) := by
  have hm := m.isLt
  have hScale : m.val - n.val + 1 + 2 ≤ sturmColumnFrameScale cap := by
    unfold sturmColumnFrameScale
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans ((natDegree_symbolicSturmQuotient_le _ _ _ _).trans
      ((Nat.sub_le _ _).trans hm.le))
  · apply (quotient_fitsDegree ha.baseDegree hb.baseDegree m.val n.val).mono
    rw [Nat.add_comm B, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · exact (quotient_fitsWeight ha.weight hb.weight m.val n.val).mono
      (sturmFrameWeight_bounds hW hScale).2.1

/-- The remainder adds at most the cap to its univariate degree bound and satisfies the scaled
coefficient bounds. -/
theorem remainder {cap : ℕ} (ha : SturmRowBounds D M a u B W) (hb : SturmRowBounds D M b u B W)
    (hW : 1 ≤ W) (m n : Fin cap) :
    SturmRowBounds D M (a.remainder b m.val n.val) (u + cap)
      (sturmColumnFrameScale cap * B) (W * sturmColumnFrameScale cap ^ 2) := by
  have hm := m.isLt
  have hScale : m.val - n.val + 1 + 2 ≤ sturmColumnFrameScale cap := by
    unfold sturmColumnFrameScale
    omega
  refine ⟨?_, ?_, ?_⟩
  · unfold SymbolicSturmRow.remainder
    split
    · exact ha.univariate.trans (Nat.le_add_right _ _)
    · apply (natDegree_symbolicSturmRemainder_le _ _ _ _).trans
      apply max_le (ha.univariate.trans (Nat.le_add_right _ _))
      have h := Nat.add_le_add ((Nat.sub_le m.val n.val).trans hm.le) hb.univariate
      simpa only [Nat.add_comm cap u] using h
  · apply (remainder_fitsDegree ha.baseDegree hb.baseDegree m.val n.val).mono
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  · exact (remainder_fitsWeight ha.weight hb.weight m.val n.val).mono
      (sturmFrameWeight_bounds hW hScale).2.2

end SturmRowBounds

end PolynomialSystems
