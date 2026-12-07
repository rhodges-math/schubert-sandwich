import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.AugmentedColumns
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.PreprocessingBounds

/-! # A uniform base-degree bound for the augmented projection -/

namespace PolynomialSystems

open Polynomial SymbolicSturmRow

variable {R : Type*} [CommRing R]

/-- This factor covers a Sylvester frame followed by one division. -/
def sturmColumnGrowth (cap : ℕ) : ℕ := 2 * ((cap + 2) * (2 * cap + 1))

private theorem removeCommon_fitsDegree_bounded {D : DegreeMeasure R}
    {a b : SymbolicSturmRow R} {B cap : ℕ}
    (ha : a.FitsDegree D B) (hb : b.FitsDegree D B)
    (m n j : Fin cap) : (a.removeCommon b m.val n.val j.val).FitsDegree D (sturmColumnGrowth
      cap * B) := by
  apply (removeCommon_fitsDegree ha hb m.val n.val j.val).mono
  rw [Nat.add_comm]
  rw [← Nat.succ_mul]
  have hf : symbolicSturmSize m.val n.val j.val + 1 ≤ 2 * cap + 1 := by
    unfold symbolicSturmSize
    have hm := m.isLt
    have hn := n.isLt
    omega
  have hw : m.val - j.val + 1 + 1 ≤ cap + 2 := by have hm := m.isLt; omega
  calc
    _ ≤ (cap + 2) * ((2 * cap + 1) * B) := Nat.mul_le_mul hw (Nat.mul_le_mul_right _ hf)
    _ ≤ sturmColumnGrowth cap * B := by
      unfold sturmColumnGrowth
      rw [Nat.mul_assoc, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by decide)

private theorem commonFactorTest_degree_bounded {D : DegreeMeasure R}
    {a b : SymbolicSturmRow R} {B cap : ℕ}
    (ha : a.FitsDegree D B) (hb : b.FitsDegree D B)
    (m n j : Fin cap) (flag : Bool) :
    D.degree (a.commonFactorTest b m.val n.val j.val flag) ≤ (2 * cap + 1) * B := by
  unfold commonFactorTest
  split
  · rw [D.degree_one]; exact Nat.zero_le _
  split
  · change D.degree (symbolicSturmMatrix a.numerator b.numerator m.val n.val j.val).det ≤ _
    apply (symbolicSturmDet_degree_le D _ _ _ _ _ B ha.1 hb.1).trans
    apply Nat.mul_le_mul_right
    unfold symbolicSturmSize
    have hm := m.isLt
    have hn := n.isLt
    omega
  · rw [D.degree_zero]; exact Nat.zero_le _

private theorem pivotTest_degree_bounded {D : DegreeMeasure R}
    {a b : SymbolicSturmRow R} {B cap : ℕ}
    (ha : a.FitsDegree D B) (hb : b.FitsDegree D B)
    (m n j : Fin cap) :
    D.degree (a.pivotTest b m.val n.val j.val) ≤ (2 * cap + 1) * B := by
  unfold pivotTest
  split
  · rw [D.degree_one]; exact Nat.zero_le _
  split
  · change D.degree (symbolicSturmMatrix a.numerator b.numerator m.val n.val j.val).det ≤ _
    apply (symbolicSturmDet_degree_le D _ _ _ _ _ B ha.1 hb.1).trans
    apply Nat.mul_le_mul_right
    unfold symbolicSturmSize
    have hm := m.isLt
    have hn := n.isLt
    omega
  · rw [D.degree_zero]; exact Nat.zero_le _

private theorem ofPolynomial_fitsDegree (D : DegreeMeasure R) (p : Polynomial R)
    {B : ℕ} (hp : D.polyCoeffDegree p ≤ B) : (ofPolynomial p).FitsDegree D B :=
  ⟨hp, by change D.degree 1 ≤ B; rw [D.degree_one]; exact Nat.zero_le _⟩

/-- Every branch uses a fixed number of fraction-free operations. -/
theorem sturmProjectionColumn_degree_le (D : DegreeMeasure R) {cap B : ℕ}
    (p g : Polynomial R) (hp : D.polyCoeffDegree p ≤ B) (hg : D.polyCoeffDegree g ≤ B)
    (site : SturmProjectionSite cap) :
    D.degree (sturmProjectionColumn p g site) ≤ sturmColumnGrowth cap ^ 4 * B := by
  rcases site with ⟨tags, arm, kind, position, flag⟩
  let T := sturmColumnGrowth cap
  let a := ofPolynomial p
  let b := ofPolynomial g
  let t := tags.tags
  let sf := a.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree
  let left := a.tarskiFirst b t
  let right := a.tarskiSecond b t
  have hT' : 2 * (cap + 2) ≤ T := by
    unfold T sturmColumnGrowth
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hT : 1 ≤ T := by omega
  have hT3 : T ^ 3 * B = T * (T ^ 2 * B) := by ring
  have hMono (x : ℕ) : x ≤ T * x := Nat.le_mul_of_pos_left _ hT
  have hPow (j : ℕ) : T ^ j * B ≤ T ^ (j + 1) * B := by
    rw [pow_succ', Nat.mul_assoc]
    exact hMono _
  have h0 (x : ℕ) : (ofPolynomial (0 : Polynomial R)).FitsDegree D x := by
    apply ofPolynomial_fitsDegree
    exact D.polyCoefficients.degree_zero.le.trans (Nat.zero_le _)
  have ha : a.FitsDegree D B := ofPolynomial_fitsDegree D p hp
  have hb : b.FitsDegree D B := ofPolynomial_fitsDegree D g hg
  have hsf : sf.FitsDegree D (T * B) :=
    removeCommon_fitsDegree_bounded ha ha.derivative (tags.1 0) (tags.1 1) (tags.1 2)
  have hl : left.FitsDegree D (T ^ 2 * B) := by
    change (sf.removeCommon b _ _ _).FitsDegree D _
    rw [pow_succ', pow_one, Nat.mul_assoc]
    exact removeCommon_fitsDegree_bounded hsf (hb.mono (hMono _)) (tags.1 3) (tags.1 4) (tags.1 5)
  have hB2 : B ≤ T ^ 2 * B := (hMono B).trans (by simpa only [pow_one] using hPow 1)
  have hv : (left.derivative.mul b).FitsDegree D (2 * (T ^ 2 * B)) := by
    simpa only [Nat.two_mul] using (hl.derivative.mul (hb.mono hB2))
  have hr : right.FitsDegree D (T ^ 3 * B) := by
    change (left.reduceTest b t.dividendDegree t.firstDegree t.dividendZero).FitsDegree D _
    unfold reduceTest
    split
    · exact h0 _
    · have hX : T ^ 2 * B ≤ 2 * (T ^ 2 * B) := Nat.le_mul_of_pos_left _ (by decide)
      have hF := remainder_fitsDegree hv (hl.mono hX) t.dividendDegree t.firstDegree
      apply hF.mono
      rw [← Nat.succ_mul, hT3]
      have hd := (tags.1 7).isLt
      have hh : t.dividendDegree - t.firstDegree + 1 + 1 ≤ cap + 2 := by
        change (tags.1 7).val - (tags.1 6).val + 1 + 1 ≤ cap + 2
        omega
      rw [← Nat.mul_assoc (t.dividendDegree - t.firstDegree + 1 + 1) 2]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right 2 hh).trans
        (by simpa only [Nat.mul_comm (cap + 2) 2] using hT'))
  let E := T ^ 3 * B
  have hlE : left.FitsDegree D E := hl.mono (hPow 2)
  have hBE : B ≤ E := hB2.trans (hPow 2)
  have hSF2 : T * B ≤ T ^ 2 * B := by simpa only [pow_one] using hPow 1
  have hsfE : sf.FitsDegree D E := hsf.mono (hSF2.trans (hPow 2))
  have hvE : (left.derivative.mul b).FitsDegree D E := by
    apply hv.mono
    change _ ≤ T ^ 3 * B
    rw [hT3]
    exact Nat.mul_le_mul_right _ ((by omega : 2 ≤ 2 * (cap + 2)).trans hT')
  have capSign : (2 * cap + 1) ≤ T := by
    unfold T sturmColumnGrowth
    rw [← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  rw [show sturmColumnGrowth cap ^ 4 * B = T * E by unfold E T; ring]
  change _ ≤ T * E
  have coeff {r : SymbolicSturmRow R} (hr : r.FitsDegree D E) (j : ℕ) :
      D.degree (r.numerator.coeff j) ≤ T * E :=
    (D.polyCoeff_degree_le _ _).trans (hr.1.trans (hMono E))
  have h2 : E + E ≤ T * E := by
    rw [← Nat.two_mul]
    exact Nat.mul_le_mul_right _ ((by omega : 2 ≤ 2 * (cap + 2)).trans hT')
  have hC : (2 * cap + 1) * E ≤ T * E := Nat.mul_le_mul_right _ capSign
  fin_cases kind
  · exact coeff (ha.mono hBE) _
  · exact coeff (ha.derivative.mono hBE) _
  · exact coeff (hb.mono hBE) _
  · exact (commonFactorTest_degree_bounded (ha.mono hBE) (ha.derivative.mono hBE)
      (tags.1 0) (tags.1 1) (position 0) flag).trans hC
  · exact coeff hsfE _
  · exact (commonFactorTest_degree_bounded hsfE (hb.mono hBE) (tags.1 3) (tags.1 4) (position
    0) flag).trans hC
  · exact coeff hlE _
  · exact coeff hvE _
  · exact coeff hr _
  · exact (pivotTest_degree_bounded hlE hr (arm 0) (arm 1) (position 0)).trans hC
  · exact (coefficientSign_degree_le hlE _).trans h2
  · exact (coefficientSign_degree_le hr _).trans h2
  · have h := localLeadingTest_degree_le hlE hr (arm 0).val (arm 1).val cap
      [(position 0).val, (position 1).val, (position 2).val] 0 (position 0).isLt.le
    refine h.trans ?_
    have hA : (arm 0).val + (arm 1).val + 1 ≤ 2 * cap + 1 := by
      have hm := (arm 0).isLt
      have hn := (arm 1).isLt
      omega
    unfold T sturmColumnGrowth
    simp only [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hA))

end PolynomialSystems
