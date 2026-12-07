import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Grid
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Stages
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedColumnBounds
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.ColumnWeight

/-! # Interpolation certificates for the augmented Sturm projection columns -/

namespace RelativizedClasses

open PolynomialSystems Polynomial
open scoped Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- All tagged Sylvester and triangular frames use the same interpolation grid. -/
abbrev sturmColumnSampleBits (vars cap W base : ℕ) : ℕ :=
  sturmTaggedSampleBits (sturmColumnOrderBudget cap) (sturmColumnWeightBudget cap W) (base ^ vars)

/-- The radix contains each determinant degree. The padded words have room
for the chart inputs, the interpolation grid, and exact signed division. -/
structure SturmColumnPrecisionBounds (q base vars cap B W a : ℕ) : Prop where
  radix : 1 < base
  degree : (sturmColumnOrderBudget cap + 1) * sturmColumnDegreeBudget cap B < base
  count : WithinExponent a (sturmColumnPrefixCount cap)
  weight : WithinExponent a (sturmColumnWeightBudget cap W)
  grid : WithinExponent a (base ^ (vars + 1))
  exponent : 6 * a + 9 ≤ q

/-- The number of coefficient blocks in a Sturm column is strictly below the available address
count. -/
theorem SturmColumnPrecisionBounds.count_lt {q base vars cap B W a : ℕ}
    (h : SturmColumnPrecisionBounds q base vars cap B W a) : sturmColumnPrefixCount cap < 2 ^ q :=
  (Nat.lt_succ_self _).trans (sturmArithmeticAddress_lt h.count h.exponent)

/-- The full radix grid fits in the reserved address space. -/
theorem SturmColumnPrecisionBounds.grid_le {q base vars cap B W a : ℕ}
    (h : SturmColumnPrecisionBounds q base vars cap B W a) : base ^ (vars + 1) ≤ 2 ^ q :=
  (h.grid.mono (by have hh := h.exponent; omega))

/-- Every matrix tag with degrees below the cap has order at most the reserved order budget. -/
theorem sturmColumnFrameOrder_le {cap : ℕ} (quotient : Bool) (m n : Fin cap) (j : ℕ) :
    (⟨quotient, m.val, n.val, j⟩ : SturmMatrixTag).order ≤ sturmColumnOrderBudget cap := by
  have hm := m.isLt
  have hn := n.isLt
  cases quotient
  · change symbolicSturmSize m.val n.val j ≤ 2 * cap + 1
    unfold symbolicSturmSize
    omega
  · change m.val - n.val + 1 ≤ 2 * cap + 1
    omega

/-- Apply the same precision to any pair of bounded intermediate rows and any
tagged determinant of their bounded degrees. -/
theorem SturmColumnPrecisionBounds.frame {q base vars cap B W a : ℕ}
    (h : SturmColumnPrecisionBounds q base vars cap B W a)
    {p r : SymbolicSturmRow (Coeff vars)}
    (hp : SturmRowBounds.InColumn (mvTotalDegreeMeasure (Fin vars) ℤ)
      (intMagnitudeMeasure.mvCoefficients (Fin vars)) p cap B W)
    (hr : SturmRowBounds.InColumn (mvTotalDegreeMeasure (Fin vars) ℤ)
      (intMagnitudeMeasure.mvCoefficients (Fin vars)) r cap B W)
    (quotient : Bool) (m n : Fin cap) (j : ℕ) :
    SturmPrefixArithmeticBounds q base (sturmColumnPrefixCount cap) (sturmColumnSampleBits
      vars cap W base)
      ⟨quotient, m.val, n.val, j⟩ p r := by
  have ho : WithinExponent a (sturmColumnOrderBudget cap) :=
    h.count.narrow (by unfold sturmColumnOrderBudget sturmColumnPrefixCount; omega)
  have he : WithinExponent a (base ^ vars) :=
    h.grid.narrow (Nat.pow_le_pow_right (by have hh := h.radix; omega) (Nat.le_succ _))
  exact SturmPrefixArithmeticBounds.ofDegreeWeight _ p r h.radix h.degree (sturmColumnFrameOrder_le
    quotient m n j)
    h.exponent ho h.weight he hp.univariate_lt hr.univariate_lt hp.baseDegree hr.baseDegree
      hp.weight hr.weight

private theorem sturmColumnGrowth_le_frameScale (cap : ℕ) :
    sturmColumnGrowth cap ≤ sturmColumnFrameScale cap ^ 2 := by
  rw [pow_two]
  unfold sturmColumnGrowth
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul (by unfold sturmColumnFrameScale; omega) (by
    unfold sturmColumnFrameScale; omega)

private theorem sturmColumnDegreeBudget_ge (cap B : ℕ) :
    sturmColumnGrowth cap ^ 4 * B ≤ sturmColumnDegreeBudget cap B := by
  have h := Nat.pow_le_pow_left (sturmColumnGrowth_le_frameScale cap) 4
  rw [← pow_mul] at h
  calc
    _ ≤ sturmColumnFrameScale cap ^ 8 * B := Nat.mul_le_mul_right _ h
    _ = B * sturmColumnFrameScale cap ^ 8 := Nat.mul_comm _ _
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by
      unfold sturmColumnFrameScale; omega) (by decide : 8 ≤ 10))

/-- Every coefficient of a Sturm projection column fits in a signed word of the chosen width. -/
theorem SturmColumnPrecisionBounds.column_signedWordFits {q base vars cap B W a : ℕ}
    (h : SturmColumnPrecisionBounds q base vars cap B W a) (p r : (Coeff vars)[X])
    (hp : ((intMagnitudeMeasure.mvCoefficients (Fin vars)).polyCoefficients).weight p ≤ 2 ^ W)
    (hr : ((intMagnitudeMeasure.mvCoefficients (Fin vars)).polyCoefficients).weight r ≤ 2 ^ W)
    (hpd : p.natDegree < cap) (hrd : r.natDegree < cap) (site : SturmProjectionSite cap)
    (e : Fin vars →₀ ℕ) : signedWordFits (2 ^ q) ((sturmProjectionColumn p r site).coeff e) := by
  apply signedWordFits_of_abs_le (sturmArithmeticAddress_lt h.weight h.exponent)
  have hWeight := (intMagnitudeMeasure.mvWeight_coeff_le (sturmProjectionColumn p r site) e).trans
    (sturmProjectionColumn_weight_le (intMagnitudeMeasure.mvCoefficients (Fin vars)) p r hp
      hr hpd hrd site)
  change ((sturmProjectionColumn p r site).coeff e).natAbs ≤ 2 ^ sturmColumnWeightBudget
    cap W at hWeight
  rw [← Int.natCast_natAbs]
  exact_mod_cast hWeight

end RelativizedClasses
