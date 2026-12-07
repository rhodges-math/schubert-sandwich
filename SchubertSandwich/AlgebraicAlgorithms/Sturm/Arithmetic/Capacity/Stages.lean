import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Rows
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.AugmentedColumns

/-! # A uniform coefficient budget for the guarded Sturm preprocessing stages -/

namespace PolynomialSystems

open Polynomial SymbolicSturmRow
open scoped Polynomial

/-- The materialized rows also include numerator terms that vanish after specialization. -/
abbrev sturmColumnPrefixCount (cap : ℕ) : ℕ := 8 * (cap + 1)

/-- Reserve matrix order `2 * cap + 1` for a Sturm projection column. -/
abbrev sturmColumnOrderBudget (cap : ℕ) : ℕ := 2 * cap + 1

/-- Scale the input coefficient degree by the tenth power of the Sturm column growth factor. -/
abbrev sturmColumnDegreeBudget (cap B : ℕ) : ℕ := B * sturmColumnFrameScale cap ^ 10

/-- Scale the input weight exponent plus one by the eighteenth power of the Sturm column growth
factor. -/
abbrev sturmColumnWeightBudget (cap W : ℕ) : ℕ := (W + 1) * sturmColumnFrameScale cap ^ 18

/-- The numerator degree, coefficient degree and weight of a row fit the reserved Sturm column
budgets. -/
abbrev SturmRowBounds.InColumn {R : Type*} [CommRing R] (D : DegreeMeasure R)
    (M : MagnitudeMeasure R)
    (r : SymbolicSturmRow R) (cap B W : ℕ) : Prop :=
  SturmRowBounds D M r (7 * cap) (sturmColumnDegreeBudget cap B) (sturmColumnWeightBudget cap W)

/-- A row within the column budgets has numerator degree strictly below the packed coefficient
count. -/
theorem SturmRowBounds.InColumn.univariate_lt {R : Type*} [CommRing R] {D : DegreeMeasure R}
    {M : MagnitudeMeasure R}
    {r : SymbolicSturmRow R} {cap B W : ℕ} (h : SturmRowBounds.InColumn D M r cap B W) :
    r.numerator.natDegree < sturmColumnPrefixCount cap := by
  exact h.univariate.trans_lt (by unfold sturmColumnPrefixCount; omega)

/-- Bounds for the two common factors and for the operands of the endpoint tests. -/
structure SturmColumnStages {R : Type*} [CommRing R] (D : DegreeMeasure R) (M : MagnitudeMeasure R)
    (p g : R[X]) {cap : ℕ} (t : BoundedTarskiTags cap) (B W : ℕ) : Prop where
  parameter : SturmRowBounds.InColumn D M (ofPolynomial p) cap B W
  derivative : SturmRowBounds.InColumn D M (ofPolynomial p).derivative cap B W
  test : SturmRowBounds.InColumn D M (ofPolynomial g) cap B W
  repeatedFactor : SturmRowBounds.InColumn D M
    ((ofPolynomial p).normalizedAt (ofPolynomial p).derivative
      t.tags.rootDegree t.tags.derivativeDegree t.tags.repeatedDegree) cap B W
  squarefree : SturmRowBounds.InColumn D M
    ((ofPolynomial p).squarefree t.tags.rootDegree t.tags.derivativeDegree t.tags.repeatedDegree)
      cap B W
  commonFactor : SturmRowBounds.InColumn D M
    (((ofPolynomial p).squarefree t.tags.rootDegree t.tags.derivativeDegree
      t.tags.repeatedDegree).normalizedAt
      (ofPolynomial g) t.tags.squarefreeDegree t.tags.testDegree t.tags.commonDegree) cap B W
  first : SturmRowBounds.InColumn D M ((ofPolynomial p).tarskiFirst (ofPolynomial g) t.tags) cap B W
  dividend : SturmRowBounds.InColumn D M
    (((ofPolynomial p).tarskiFirst (ofPolynomial g) t.tags).derivative.mul (ofPolynomial g)) cap B W
  second : SturmRowBounds.InColumn D M ((ofPolynomial p).tarskiSecond (ofPolynomial g)
    t.tags) cap B W
  endpoint : ∀ (m n j : Fin cap), SturmRowBounds.InColumn D M
    (((ofPolynomial p).tarskiFirst (ofPolynomial g) t.tags).normalizedAt
      ((ofPolynomial p).tarskiSecond (ofPolynomial g) t.tags) m.val n.val j.val) cap B W

/-- Input degree and weight bounds imply the budgets for every stage of a Sturm projection
column. -/
theorem SturmColumnStages.ofDegreeWeight {R : Type*} [CommRing R]
    (D : DegreeMeasure R) (M : MagnitudeMeasure R) {cap B W : ℕ} (p g : R[X])
      (t : BoundedTarskiTags cap)
    (hpd : p.natDegree < cap) (hgd : g.natDegree < cap)
    (hpB : D.polyCoeffDegree p ≤ B) (hgB : D.polyCoeffDegree g ≤ B)
    (hpW : M.polyCoefficients.weight p ≤ 2 ^ W) (hgW : M.polyCoefficients.weight g ≤ 2 ^ W) :
    SturmColumnStages D M p g t B W := by
  let T := sturmColumnFrameScale cap
  let BD := fun k : ℕ => B * T ^ k
  let EW := fun k : ℕ => (W + 1) * T ^ k
  let a := ofPolynomial p
  let b := ofPolynomial g
  let v := t.tags
  let sf := a.squarefree v.rootDegree v.derivativeDegree v.repeatedDegree
  let left := a.tarskiFirst b v
  let right := a.tarskiSecond b v
  have hT : 2 ≤ T := by unfold T sturmColumnFrameScale; omega
  have hTcap : cap + 1 ≤ T := by unfold T sturmColumnFrameScale; omega
  have hEW (k : ℕ) : 1 ≤ EW k := Nat.mul_pos (Nat.succ_pos W) (Nat.pow_pos (by omega))
  have hDmono {i j : ℕ} (h : i ≤ j) : BD i ≤ BD j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have hWmono {i j : ℕ} (h : i ≤ j) : EW i ≤ EW j :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have stepD (k : ℕ) : T * BD k = BD (k + 1) := by
    dsimp only [BD]
    rw [pow_succ']
    ring
  have stepW (k l : ℕ) : EW k * T ^ l = EW (k + l) := by
    dsimp only [EW]
    rw [pow_add, Nat.mul_assoc]
  have hDadd (k : ℕ) : BD k + BD k ≤ BD (k + 1) := by
    rw [← stepD, ← Nat.two_mul]
    exact Nat.mul_le_mul_right _ hT
  have hWadd (k : ℕ) : EW k + EW k ≤ EW (k + 1) := by
    rw [← stepW k 1, pow_one, ← Nat.mul_two]
    exact Nat.mul_le_mul_left _ hT
  have hDeriv {r : SymbolicSturmRow R} {i j : ℕ} (h : SturmRowBounds D M r cap (BD i) (EW j)) :
      SturmRowBounds D M r.derivative cap (BD i) (EW (j + 1)) := by
    apply h.derivative.mono le_rfl le_rfl
    rw [← stepW j 1, pow_one]
    calc
      _ ≤ EW j * cap + EW j :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (hEW j)) _
      _ = EW j * (cap + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_left _ hTcap
  have ha : SturmRowBounds D M a cap (BD 0) (EW 0) := by
    simpa only [BD, EW, pow_zero, Nat.mul_one] using
      (SturmRowBounds.ofPolynomial (D := D) (M := M) hpd.le hpB
        (hpW.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ W))))
  have hb : SturmRowBounds D M b cap (BD 0) (EW 0) := by
    simpa only [BD, EW, pow_zero, Nat.mul_one] using
      (SturmRowBounds.ofPolynomial (D := D) (M := M) hgd.le hgB
        (hgW.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ W))))
  have had : SturmRowBounds D M a.derivative cap (BD 0) (EW 1) := hDeriv ha
  have hRepeated : SturmRowBounds D M
      (a.normalizedAt a.derivative v.rootDegree v.derivativeDegree v.repeatedDegree) (cap + 2 * cap)
        (BD 1) (EW 3) := by
    have h := (ha.mono le_rfl le_rfl (hWmono (by decide : 0 ≤ 1))).normalizedAt had (hEW 1)
      (t.1 0) (t.1 1) (t.1 2)
    rw [stepD, stepW] at h
    exact h
  have hsf : SturmRowBounds D M sf cap (BD 2) (EW 5) := by
    have h := (ha.mono le_rfl (hDmono (by decide : 0 ≤ 1)) (hWmono (by decide : 0 ≤ 3))).quotient
      hRepeated (hEW 3) (t.1 0) (t.1 2)
    rw [stepD, stepW] at h
    exact h
  have hCommon : SturmRowBounds D M
      (sf.normalizedAt b v.squarefreeDegree v.testDegree v.commonDegree) (cap + 2 * cap)
        (BD 3) (EW 7) := by
    have h := hsf.normalizedAt
      (hb.mono le_rfl (hDmono (by decide : 0 ≤ 2)) (hWmono (by decide : 0 ≤ 5)))
      (hEW 5) (t.1 3) (t.1 4) (t.1 5)
    rw [stepD, stepW] at h
    exact h
  have hLeft : SturmRowBounds D M left cap (BD 4) (EW 9) := by
    have h := (hsf.mono le_rfl (hDmono (by decide : 2 ≤ 3)) (hWmono (by decide : 5 ≤ 7))).quotient
      hCommon (hEW 7) (t.1 3) (t.1 5)
    rw [stepD, stepW] at h
    exact h
  have hDiv : SturmRowBounds D M (left.derivative.mul b) (cap + cap) (BD 5) (EW 11) := by
    have h := (hDeriv hLeft).mul (hb.mono le_rfl (hDmono (by decide : 0 ≤ 4)) (hWmono
      (by decide : 0 ≤ 10)))
    exact h.mono le_rfl (hDadd 4) (hWadd 10)
  have hRight : SturmRowBounds D M right (cap + cap + cap) (BD 6) (EW 13) := by
    change SturmRowBounds D M (left.reduceTest b v.dividendDegree v.firstDegree v.dividendZero)
      _ _ _
    unfold reduceTest
    split
    · apply SturmRowBounds.ofPolynomial
      · rw [natDegree_zero]; exact Nat.zero_le _
      · exact D.polyCoefficients.degree_zero.le.trans (Nat.zero_le _)
      · rw [M.polyCoefficients.weight_zero]; exact Nat.zero_le _
    · have h := hDiv.remainder
        (hLeft.mono (Nat.le_add_right _ _) (hDmono (by decide : 4 ≤ 5)) (hWmono (by decide : 9
          ≤ 11)))
        (hEW 11) (t.1 7) (t.1 6)
      rw [stepD, stepW] at h
      exact h
  have hEnd (m n j : Fin cap) : SturmRowBounds D M (left.normalizedAt right m.val n.val j.val)
      (cap + cap + cap + 2 * cap) (BD 7) (EW 15) := by
    have h := (hLeft.mono (by omega : cap ≤ cap + cap + cap)
      (hDmono (by decide : 4 ≤ 6)) (hWmono (by decide : 9 ≤ 13))).normalizedAt hRight (hEW 13) m n j
    rw [stepD, stepW] at h
    exact h
  have finish {r : SymbolicSturmRow R} {u i j : ℕ} (h : SturmRowBounds D M r u (BD i) (EW j))
      (hu : u ≤ 7 * cap) (hi : i ≤ 10) (hj : j ≤ 18) : SturmRowBounds.InColumn D M r cap B W :=
    h.mono hu (hDmono hi) (hWmono hj)
  exact ⟨finish (i := 0) (j := 0) ha (by omega) (by decide) (by decide), finish (i := 0) (j :=
    1) had (by omega) (by decide) (by decide),
    finish (i := 0) (j := 0) hb (by omega) (by decide) (by decide), finish (i := 1) (j :=
      3) hRepeated (by omega) (by decide) (by decide),
    finish (i := 2) (j := 5) hsf (by omega) (by decide) (by decide), finish (i := 3) (j :=
      7) hCommon (by omega) (by decide) (by decide),
    finish (i := 4) (j := 9) hLeft (by omega) (by decide) (by decide), finish (i := 5) (j :=
      11) hDiv (by omega) (by decide) (by decide),
    finish (i := 6) (j := 13) hRight (by omega) (by decide) (by decide),
    fun m n j => finish (i := 7) (j := 15) (hEnd m n j) (by omega) (by decide) (by decide)⟩

end PolynomialSystems
