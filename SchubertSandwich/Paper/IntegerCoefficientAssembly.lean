import SchubertSandwich.Paper.RationalCoefficientAssembly
import SchubertSandwich.DyadicEvaluation.Rotations.FactorLoopFP
import SchubertSandwich.LinearProgramming.Words.Bounds

/-!
# Common integer numerators for affine coefficients

Each scalar evaluator output has denominator `2^(a+1)`. A single extra denominator bit
represents target-coordinate averages and the complete marker by integer additions alone.
-/

noncomputable section

namespace Sandwich

open CompactIncidence DyadicEvaluation Complexity LinearProgramming

/-- One integer numerator for a target coordinate, at twice the scalar denominator. -/
def integerHermitianNumerator (re im : ℕ → ℕ → ℤ) (i j : ℕ) : ℤ :=
  if i = j then 2 * im i i else if j < i then im i j + im j i else re i j - re j i

/-- Select the matrix block and decode its diagonal-first Hermitian coordinate. -/
def integerTargetNumerator (n : ℕ) (re im : Bool → ℕ → ℕ → ℤ) (row : ℕ) : ℤ :=
  let ij := hermitianCoordinateDecode n (row % (n * n))
  integerHermitianNumerator (re (decide (row / (n * n) ≠ 0)))
    (im (decide (row / (n * n) ≠ 0))) ij.1 ij.2

/-- Rational division of the integer coordinate numerator gives the intended coordinate. -/
theorem integerHermitianNumerator_quotient {n : ℕ} (re im : ℕ → ℕ → ℤ)
    (D : ℚ) (hD : D ≠ 0) (i j : Fin n) :
    (integerHermitianNumerator re im i.val j.val : ℚ) / (2 * D) =
      rationalHermitianCoords (fun i j => (re i.val j.val : ℚ) / D)
        (fun i j => (im i.val j.val : ℚ) / D) i j := by
  unfold integerHermitianNumerator rationalHermitianCoords
  simp only [Fin.val_inj, ← Fin.lt_def]
  split_ifs
  all_goals push_cast
  all_goals field_simp

/-- Natural row decoding agrees with the sole finite target-index equivalence. -/
theorem integerTargetNumerator_quotient {n : ℕ} (re im : Bool → ℕ → ℕ → ℤ)
    (D : ℚ) (hD : D ≠ 0) (a : Fin (2 * (n * n))) :
    (integerTargetNumerator n re im a.val : ℚ) / (2 * D) =
      rationalTargetCoords
        (fun b i j => (re (decide (b.val ≠ 0)) i.val j.val : ℚ) / D)
        (fun b i j => (im (decide (b.val ≠ 0)) i.val j.val : ℚ) / D) a := by
  unfold integerTargetNumerator rationalTargetCoords
  dsimp only
  rw [← targetIndexEquiv_symm_fst_val a, ← targetIndexEquiv_symm_row_val a,
    ← targetIndexEquiv_symm_col_val a]
  exact integerHermitianNumerator_quotient _ _ D hD _ _

/-- The integer marker value or derivative numerator, with its constant only at order zero. -/
def integerTraceJetNumerator (n a component : ℕ) (re : Bool → ℕ → ℕ → ℤ) : ℤ :=
  (if component = 0 then 4 * n * (2 : ℤ) ^ (a + 2) else 0) -
    4 * ∑ i ∈ Finset.range n, re false i i - 4 * ∑ i ∈ Finset.range n, re true i i

/-- The integer marker value numerator at the same denominator as every target coordinate. -/
def integerTraceMarkerNumerator (n a : ℕ) (re : Bool → ℕ → ℕ → ℤ) : ℤ :=
  integerTraceJetNumerator n a 0 re

/-- The common integer marker numerator gives exactly the rational trace expression. -/
theorem integerTraceMarkerNumerator_quotient (n a : ℕ) (re : Bool → ℕ → ℕ → ℤ) :
    (integerTraceMarkerNumerator n a re : ℚ) / (2 : ℚ) ^ (a + 2) =
      rationalTraceMarker (n := n) (fun b i j =>
        (re (decide (b.val ≠ 0)) i.val j.val : ℚ) / (2 : ℚ) ^ (a + 1)) := by
  unfold integerTraceMarkerNumerator integerTraceJetNumerator rationalTraceMarker
  simp only [Fin.val_zero, Fin.val_one, ne_eq, not_true_eq_false, decide_false,
    one_ne_zero, not_false_eq_true, decide_true]
  rw [Fin.sum_univ_eq_sum_range (fun i => (re false i i : ℚ) / (2 : ℚ) ^ (a + 1)) n,
    Fin.sum_univ_eq_sum_range (fun i => (re true i i : ℚ) / (2 : ℚ) ^ (a + 1)) n]
  push_cast
  rw [← Finset.sum_div, ← Finset.sum_div]
  have hpow : (2 : ℚ) ^ (a + 2) = 2 * (2 : ℚ) ^ (a + 1) := by
    rw [show a + 2 = (a + 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]
  field_simp
  ring

/-- The same trace program represents value and derivative components at one dyadic denominator. -/
theorem integerTraceJetNumerator_quotient (n a component : ℕ)
    (re : Bool → ℕ → ℕ → ℤ) :
    (integerTraceJetNumerator n a component re : ℚ) / (2 : ℚ) ^ (a + 2) =
      (if component = 0 then (4 * n : ℚ) else 0) -
        2 * ∑ i : Fin n, (re false i.val i.val : ℚ) / (2 : ℚ) ^ (a + 1) -
        2 * ∑ i : Fin n, (re true i.val i.val : ℚ) / (2 : ℚ) ^ (a + 1) := by
  have hpow : (2 : ℚ) ^ (a + 2) = 2 * (2 : ℚ) ^ (a + 1) := by
    rw [show a + 2 = (a + 1) + 1 by omega, pow_succ]
    ring
  unfold integerTraceJetNumerator
  rw [Fin.sum_univ_eq_sum_range (fun i => (re false i i : ℚ) / (2 : ℚ) ^ (a + 1)) n,
    Fin.sum_univ_eq_sum_range (fun i => (re true i i : ℚ) / (2 : ℚ) ^ (a + 1)) n]
  split_ifs
  all_goals push_cast
  all_goals rw [hpow, ← Finset.sum_div, ← Finset.sum_div]
  all_goals field_simp
  all_goals ring

/-- The coordinate and trace numerators interpret as the sole rational affine record. -/
theorem rationalCoefficientData_eq_ofIntegerData (n a : ℕ)
    (valueRe valueIm : Bool → ℕ → ℕ → ℤ)
    (firstRe firstIm : ℕ → Bool → ℕ → ℕ → ℤ) :
    rationalCoefficientData (n := n)
      (fun b i j => (valueRe (decide (b.val ≠ 0)) i.val j.val : ℚ) / (2 : ℚ) ^ (a + 1))
      (fun b i j => (valueIm (decide (b.val ≠ 0)) i.val j.val : ℚ) / (2 : ℚ) ^ (a + 1))
      (fun k b i j =>
        (firstRe k.val (decide (b.val ≠ 0)) i.val j.val : ℚ) / (2 : ℚ) ^ (a + 1))
      (fun k b i j =>
        (firstIm k.val (decide (b.val ≠ 0)) i.val j.val : ℚ) / (2 : ℚ) ^ (a + 1)) =
      CubeCovers.RationalAffineData.ofIntegerData ((2 : ℤ) ^ (a + 2))
        (fun i j => integerTargetNumerator n (firstRe j.val) (firstIm j.val) i.val)
        (fun i => integerTargetNumerator n valueRe valueIm i.val)
        (integerTraceMarkerNumerator n a valueRe) := by
  have hpow : (2 : ℚ) ^ (a + 2) = 2 * (2 : ℚ) ^ (a + 1) := by
    rw [show a + 2 = (a + 1) + 1 by omega, pow_succ]
    ring
  unfold rationalCoefficientData CubeCovers.RationalAffineData.ofIntegerData
  congr 1
  · funext i
    simpa only [Int.cast_pow, Int.cast_ofNat, hpow] using
      (integerTargetNumerator_quotient valueRe valueIm ((2 : ℚ) ^ (a + 1))
        (by positivity) i).symm
  · funext i j
    simpa only [Int.cast_pow, Int.cast_ofNat, hpow] using
      (integerTargetNumerator_quotient (firstRe j.val) (firstIm j.val)
        ((2 : ℚ) ^ (a + 1)) (by positivity) i).symm
  · simpa only [Int.cast_pow, Int.cast_ofNat] using
      (integerTraceMarkerNumerator_quotient n a valueRe).symm

/-- A nonzero common integer rescaling preserves the interpreted coefficient record. -/
theorem rationalCoefficientData.integer_rescale (n a : ℕ)
    (valueRe valueIm : Bool → ℕ → ℕ → ℤ)
    (firstRe firstIm : ℕ → Bool → ℕ → ℕ → ℤ) (k : ℤ) (hk : k ≠ 0) :
    rationalCoefficientData (n := n)
      (fun b i j => (valueRe (decide (b.val ≠ 0)) i.val j.val : ℚ) / (2 : ℚ) ^ (a + 1))
      (fun b i j => (valueIm (decide (b.val ≠ 0)) i.val j.val : ℚ) / (2 : ℚ) ^ (a + 1))
      (fun c b i j =>
        (firstRe c.val (decide (b.val ≠ 0)) i.val j.val : ℚ) / (2 : ℚ) ^ (a + 1))
      (fun c b i j =>
        (firstIm c.val (decide (b.val ≠ 0)) i.val j.val : ℚ) / (2 : ℚ) ^ (a + 1)) =
      CubeCovers.RationalAffineData.ofIntegerData (k * (2 : ℤ) ^ (a + 2))
        (fun i j => k * integerTargetNumerator n (firstRe j.val) (firstIm j.val) i.val)
        (fun i => k * integerTargetNumerator n valueRe valueIm i.val)
        (k * integerTraceMarkerNumerator n a valueRe) := by
  rw [rationalCoefficientData_eq_ofIntegerData]
  have hkQ : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  unfold CubeCovers.RationalAffineData.ofIntegerData
  congr 1
  · funext i
    push_cast
    field_simp
  · funext i j
    push_cast
    field_simp
  · push_cast
    field_simp

/-- Fitting scalar entries give a uniform integer target-coordinate magnitude budget. -/
theorem integerHermitianNumerator_abs_le (u : ℕ) (re im : ℕ → ℕ → ℤ)
    (hre : ∀ i j, |re i j| ≤ (2 : ℤ) ^ u) (him : ∀ i j, |im i j| ≤ (2 : ℤ) ^ u)
    (i j : ℕ) : |integerHermitianNumerator re im i j| ≤ (2 : ℤ) ^ (2 * u + 1) := by
  unfold integerHermitianNumerator
  split_ifs
  · exact (abs_mul_le_two_pow (by norm_num : |(2 : ℤ)| ≤ (2 : ℤ) ^ 1) (him i i)).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))
  · simpa only [two_mul] using abs_add_le_two_pow (him i j) (him j i)
  · simpa only [two_mul] using abs_sub_le_two_pow (hre i j) (hre j i)

/-- Natural target-row decoding preserves the same integer magnitude bound on every query. -/
theorem integerTargetNumerator_abs_le (n u : ℕ) (re im : Bool → ℕ → ℕ → ℤ)
    (hre : ∀ b i j, |re b i j| ≤ (2 : ℤ) ^ u)
    (him : ∀ b i j, |im b i j| ≤ (2 : ℤ) ^ u) (row : ℕ) :
    |integerTargetNumerator n re im row| ≤ (2 : ℤ) ^ (2 * u + 1) := by
  exact integerHermitianNumerator_abs_le u _ _ (hre _) (him _) _ _

/-- Separate scalar budgets give a conservative bound before instantiating the trace sums. -/
private theorem marker_integer_budget (n a u : ℕ) (s t : ℤ)
    (hs : |s| ≤ n * (2 : ℤ) ^ u) (ht : |t| ≤ n * (2 : ℤ) ^ u) :
    |4 * n * (2 : ℤ) ^ (a + 2) - 4 * s - 4 * t| ≤
      (2 : ℤ) ^ (3 * n + a + 2 * u + 10) := by
  have hn : |(n : ℤ)| ≤ (2 : ℤ) ^ n := by
    rw [abs_of_nonneg (Nat.cast_nonneg n)]
    exact_mod_cast (show n < 2 ^ n from Nat.lt_two_pow_self).le
  have hs' : |s| ≤ (2 : ℤ) ^ (n + u) := by
    rw [pow_add]
    exact hs.trans (mul_le_mul_of_nonneg_right
      (by simpa only [abs_of_nonneg (show (0 : ℤ) ≤ n from Nat.cast_nonneg n)] using hn)
      (by positivity))
  have ht' : |t| ≤ (2 : ℤ) ^ (n + u) := by
    rw [pow_add]
    exact ht.trans (mul_le_mul_of_nonneg_right
      (by simpa only [abs_of_nonneg (show (0 : ℤ) ≤ n from Nat.cast_nonneg n)] using hn)
      (by positivity))
  have hfour : |(4 : ℤ)| ≤ (2 : ℤ) ^ 2 := by norm_num
  have hpower : |(2 : ℤ) ^ (a + 2)| ≤ (2 : ℤ) ^ (a + 2) := by
    rw [abs_of_nonneg (by positivity)]
  have hconstant := abs_mul_le_two_pow (abs_mul_le_two_pow hfour hn) hpower
  have hbound := abs_sub_le_two_pow
    (abs_sub_le_two_pow hconstant (abs_mul_le_two_pow hfour hs'))
    (abs_mul_le_two_pow hfour ht')
  simpa only [show 2 + n + (a + 2) + (2 + (n + u)) + 1 +
    (2 + (n + u)) + 1 = 3 * n + a + 2 * u + 10 by omega] using hbound

/-- The complete integer marker has a polynomial binary magnitude exponent at every rank. -/
theorem integerTraceMarkerNumerator_abs_le (n a u : ℕ) (re : Bool → ℕ → ℕ → ℤ)
    (hre : ∀ b i j, |re b i j| ≤ (2 : ℤ) ^ u) :
    |integerTraceMarkerNumerator n a re| ≤ (2 : ℤ) ^ (3 * n + a + 2 * u + 10) := by
  have hs (b : Bool) : |∑ i ∈ Finset.range n, re b i i| ≤ n * (2 : ℤ) ^ u := by
    calc
      _ ≤ ∑ i ∈ Finset.range n, |re b i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range n, (2 : ℤ) ^ u :=
        Finset.sum_le_sum (fun i _ => hre b i i)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact marker_integer_budget n a u _ _ (hs false) (hs true)

/-- A common polynomial magnitude exponent covers every trace jet component. -/
theorem integerTraceJetNumerator_abs_le (n a u component : ℕ)
    (re : Bool → ℕ → ℕ → ℤ) (hre : ∀ b i j, |re b i j| ≤ (2 : ℤ) ^ u) :
    |integerTraceJetNumerator n a component re| ≤
      (2 : ℤ) ^ (4 * n + 2 * a + 2 * u + 17) := by
  have hm := integerTraceMarkerNumerator_abs_le n a u re hre
  by_cases hc : component = 0
  · subst component
    exact hm.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  · have heq : integerTraceJetNumerator n a component re =
        integerTraceMarkerNumerator n a re - 4 * n * (2 : ℤ) ^ (a + 2) := by
      simp only [integerTraceJetNumerator, integerTraceMarkerNumerator, ite_eq_right hc,
        ite_true]
      ring
    have hn : |(n : ℤ)| ≤ (2 : ℤ) ^ n := by
      rw [abs_of_nonneg (Nat.cast_nonneg n)]
      exact_mod_cast (show n < 2 ^ n from Nat.lt_two_pow_self).le
    have hconst := abs_mul_le_two_pow
      (abs_mul_le_two_pow (by norm_num : |(4 : ℤ)| ≤ (2 : ℤ) ^ 2) hn)
      (show |(2 : ℤ) ^ (a + 2)| ≤ (2 : ℤ) ^ (a + 2) from by
        rw [abs_of_nonneg (by positivity)])
    rw [heq]
    exact (abs_sub_le_two_pow hm hconst).trans
      (pow_le_pow_right₀ (by norm_num) (by omega))

/-- A dyadic common-denominator rescaling adds only its exponent to the target budget. -/
theorem integerTargetNumerator_rescale_abs_le (n u k : ℕ) (re im : Bool → ℕ → ℕ → ℤ)
    (hre : ∀ b i j, |re b i j| ≤ (2 : ℤ) ^ u)
    (him : ∀ b i j, |im b i j| ≤ (2 : ℤ) ^ u) (row : ℕ) :
    |(2 : ℤ) ^ k * integerTargetNumerator n re im row| ≤ (2 : ℤ) ^ (2 * u + 1 + k) := by
  have h := abs_mul_le_two_pow (a := (2 : ℤ) ^ k) (u := k) (by simp)
    (integerTargetNumerator_abs_le n u re im hre him row)
  simpa only [show k + (2 * u + 1) = 2 * u + 1 + k by omega] using h

/-- The same dyadic rescaling adds only its exponent to the complete marker budget. -/
theorem integerTraceMarkerNumerator.rescale_bound (n a u k : ℕ)
    (re : Bool → ℕ → ℕ → ℤ) (hre : ∀ b i j, |re b i j| ≤ (2 : ℤ) ^ u) :
    |(2 : ℤ) ^ k * integerTraceMarkerNumerator n a re| ≤
      (2 : ℤ) ^ (3 * n + a + 2 * u + 10 + k) := by
  have h := abs_mul_le_two_pow (a := (2 : ℤ) ^ k) (u := k) (by simp)
    (integerTraceMarkerNumerator_abs_le n a u re hre)
  simpa only [show k + (3 * n + a + 2 * u + 10) = 3 * n + a + 2 * u + 10 + k by omega] using h

end Sandwich
