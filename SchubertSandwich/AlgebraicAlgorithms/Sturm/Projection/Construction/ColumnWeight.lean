import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.AugmentedColumns
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.PreprocessingBounds

/-! # Coefficient weights of the augmented Sturm projection columns -/

namespace PolynomialSystems

open Polynomial SymbolicSturmRow

private abbrev columnScale (cap : ℕ) : ℕ := 8 * (cap + 2)

private theorem frameExponent_le {E s T : ℕ} (hE : 1 ≤ E) (hs : s + 2 ≤ T) :
    s * s + E * s + (s + E + 1) + 1 ≤ E * T ^ 2 := by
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

private theorem determinantExponent {E s T : ℕ} (hE : 1 ≤ E) (hs : s + 2 ≤ T) :
    WithinExponent (E * T ^ 2) (s.factorial * (2 ^ E) ^ s) := by
  apply ((WithinExponent.self s).factorial.mul ((show WithinExponent E (2 ^ E) from le_rfl).pow
    s)).mono
  exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (frameExponent_le hE hs))

private theorem sylvesterExponent {E s T : ℕ} (hE : 1 ≤ E) (hs : s + 2 ≤ T) :
    WithinExponent (E * T ^ 2) (sylvesterWeightBound s (2 ^ E)) := by
  have hB : WithinExponent E (2 ^ E) := le_rfl
  have h := hB.add (((WithinExponent.self s).factorial.mul (hB.pow s)).mul
    (((WithinExponent.self s).mul hB).succ))
  apply h.mono
  rw [max_eq_right (by omega : E ≤ s * s + E * s + (s + E + 1))]
  exact frameExponent_le hE hs

private theorem quotientExponent {E w T : ℕ} (hE : 1 ≤ E) (hw : w + 2 ≤ T) :
    WithinExponent (E * T ^ 2)
      (2 ^ E * max (w * (w.factorial * (2 ^ E) ^ w)) ((2 ^ E) ^ w)) := by
  have hB : WithinExponent E (2 ^ E) := le_rfl
  have hQ := (WithinExponent.self w).mul ((WithinExponent.self w).factorial.mul (hB.pow w))
  have hM : WithinExponent (w + (w * w + E * w))
      (max (w * (w.factorial * (2 ^ E) ^ w)) ((2 ^ E) ^ w)) :=
    max_le hQ ((hB.pow w).mono (by omega))
  exact (hB.mul hM).mono (by
    have h := frameExponent_le hE hw
    omega)

private theorem remainderFrameExponent {E w T : ℕ} (hE : 1 ≤ E) (hw : w + 2 ≤ T) :
    WithinExponent (E * T ^ 2) (remainderWeightBound w (2 ^ E)) := by
  have hB : WithinExponent E (2 ^ E) := le_rfl
  have hQ := (WithinExponent.self w).mul ((WithinExponent.self w).factorial.mul (hB.pow w))
  have h := hB.add (((hB.pow w).mul hB).add (hQ.mul hB))
  apply h.mono
  rw [max_eq_right (by omega : E * w + E ≤ w + (w * w + E * w) + E),
    max_eq_right (by omega : E ≤ w + (w * w + E * w) + E + 1)]
  have h' := frameExponent_le hE hw
  omega

private theorem frameSize_le {cap : ℕ} (m n : Fin cap) (j : ℕ) :
    symbolicSturmSize m.val n.val j + 2 ≤ columnScale cap := by
  have hm := m.isLt
  have hn := n.isLt
  unfold columnScale symbolicSturmSize
  omega

private theorem divisionSize_le {cap : ℕ} (m : Fin cap) (n : ℕ) :
    m.val - n + 1 + 2 ≤ columnScale cap := by
  have hm := m.isLt
  unfold columnScale
  omega

private theorem exponent_before_growth {E T : ℕ} (hT : 1 ≤ T) (k : ℕ) :
    E ≤ E * T ^ k :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos hT)

variable {R : Type*} [CommRing R]

private theorem normalized_fitsExponent {D : MagnitudeMeasure R}
    {a b : SymbolicSturmRow R} {E cap : ℕ} (hE : 1 ≤ E)
    (ha : a.FitsWeight D (2 ^ E)) (hb : b.FitsWeight D (2 ^ E))
    (m n : Fin cap) (j : ℕ) :
    (a.normalizedAt b m.val n.val j).FitsWeight D (2 ^ (E * columnScale cap ^ 2)) :=
  (normalizedAt_fitsWeight (Nat.two_pow_pos _) ha hb _ _ _).mono
    (sylvesterExponent hE (frameSize_le m n j))

private theorem removeCommon_fitsExponent {D : MagnitudeMeasure R}
    {a b : SymbolicSturmRow R} {E cap : ℕ} (hE : 1 ≤ E)
    (ha : a.FitsWeight D (2 ^ E)) (hb : b.FitsWeight D (2 ^ E))
    (m n j : Fin cap) :
    (a.removeCommon b m.val n.val j.val).FitsWeight D (2 ^ (E * columnScale cap ^ 4)) := by
  let T := columnScale cap
  have hT : 1 ≤ T := by unfold T columnScale; omega
  have grow : E ≤ E * T ^ 2 := exponent_before_growth hT 2
  have hA := normalized_fitsExponent hE ha hb m n j.val
  have hQ := quotient_fitsWeight
    (ha.mono (Nat.pow_le_pow_right (by decide) grow)) hA m.val j.val
  apply hQ.mono
  have out := quotientExponent (hE.trans grow) (divisionSize_le m j.val)
  change WithinExponent ((E * T ^ 2) * T ^ 2) _ at out
  rwa [Nat.mul_assoc, ← pow_add] at out

private theorem remainder_fitsExponent {D : MagnitudeMeasure R}
    {a b : SymbolicSturmRow R} {E cap : ℕ} (hE : 1 ≤ E)
    (ha : a.FitsWeight D (2 ^ E)) (hb : b.FitsWeight D (2 ^ E))
    (m n : Fin cap) :
    (a.remainder b m.val n.val).FitsWeight D (2 ^ (E * columnScale cap ^ 2)) :=
  (remainder_fitsWeight ha hb _ _).mono (remainderFrameExponent hE (divisionSize_le m n.val))

private theorem ofPolynomial_fitsExponent (D : MagnitudeMeasure R) (p : R[X]) {E : ℕ}
    (hp : WithinExponent E (D.polyCoefficients.weight p)) :
    (ofPolynomial p).FitsWeight D (2 ^ E) :=
  ⟨hp, by change D.weight 1 ≤ _; rw [D.weight_one]; exact WithinExponent.one E⟩

private theorem removeCommon_numerator_degree (a b : SymbolicSturmRow R) (m n j : ℕ) :
    (a.removeCommon b m n j).numerator.natDegree ≤ m :=
  (natDegree_C_mul_le _ _).trans ((natDegree_symbolicSturmQuotient_le _ _ _ _).trans
    (Nat.sub_le _ _))

private theorem commonFactor_fitsExponent {D : MagnitudeMeasure R}
    {a b : SymbolicSturmRow R} {E cap : ℕ} (hE : 1 ≤ E)
    (ha : a.FitsWeight D (2 ^ E)) (hb : b.FitsWeight D (2 ^ E))
    (m n j : Fin cap) (flag : Bool) :
    WithinExponent (E * columnScale cap ^ 2) (D.weight (a.commonFactorTest b m.val n.val
      j.val flag)) := by
  unfold commonFactorTest
  split
  · rw [D.weight_one]
    exact WithinExponent.one _
  split
  · exact (determinantExponent hE (frameSize_le m n j.val)).narrow
      (symbolicSturmDet_weight_le D _ _ m.val n.val j.val _ ha.1 hb.1)
  · rw [D.weight_zero]
    exact Nat.zero_le _

private theorem pivot_fitsExponent {D : MagnitudeMeasure R}
    {a b : SymbolicSturmRow R} {E cap : ℕ} (hE : 1 ≤ E)
    (ha : a.FitsWeight D (2 ^ E)) (hb : b.FitsWeight D (2 ^ E))
    (m n j : Fin cap) :
    WithinExponent (E * columnScale cap ^ 2) (D.weight (a.pivotTest b m.val n.val j.val)) := by
  unfold pivotTest
  split
  · rw [D.weight_one]
    exact WithinExponent.one _
  split
  · exact (determinantExponent hE (frameSize_le m n j.val)).narrow
      (symbolicSturmDet_weight_le D _ _ m.val n.val j.val _ ha.1 hb.1)
  · rw [D.weight_zero]
    exact Nat.zero_le _

private theorem localTest_fitsExponent {D : MagnitudeMeasure R}
    {a b : SymbolicSturmRow R} {E cap : ℕ} (hE : 1 ≤ E)
    (ha : a.FitsWeight D (2 ^ E)) (hb : b.FitsWeight D (2 ^ E))
    (m n u v w : Fin cap) :
    WithinExponent (E * columnScale cap ^ 5)
      (D.weight (RelativizedClasses.sturmLocalDegreeTest a b m.val n.val u.val v.val w.val)) := by
  let T := columnScale cap
  have hT : 2 ≤ T := by unfold T columnScale; omega
  have hG : 1 ≤ E * T ^ 2 := hE.trans (exponent_before_growth (by omega : 1 ≤ T) 2)
  have hA := normalized_fitsExponent hE ha hb m n u.val
  have hC := normalized_fitsExponent hE ha hb m n v.val
  have hR := remainder_fitsExponent hG hA.neg hC u v
  have h := coefficientSign_weight_le hR w.val
  have hW : WithinExponent ((E * T ^ 2 * T ^ 2) * 2)
      ((2 ^ (E * T ^ 2 * T ^ 2)) ^ 2) :=
    (show WithinExponent (E * T ^ 2 * T ^ 2) (2 ^ (E * T ^ 2 * T ^ 2)) from le_rfl).pow 2
  change WithinExponent (E * T ^ 5) _
  apply (hW.narrow h).mono
  rw [Nat.mul_assoc E, ← pow_add]
  change E * T ^ 4 * 2 ≤ _
  rw [pow_succ T 4, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ hT

/-- Coefficient weight grows by a fixed power of the tag capacity. The bound applies to every
guarded column. -/
theorem sturmProjectionColumn_weight_le (D : MagnitudeMeasure R) {cap B : ℕ}
    (p g : R[X]) (hp : D.polyCoefficients.weight p ≤ 2 ^ B) (hg : D.polyCoefficients.weight g
      ≤ 2 ^ B)
    (hpd : p.natDegree < cap) (hgd : g.natDegree < cap) (site : SturmProjectionSite cap) :
    WithinExponent ((B + 1) * (8 * (cap + 2)) ^ 18) (D.weight (sturmProjectionColumn p g
      site)) := by
  rcases site with ⟨tags, arm, kind, position, flag⟩
  let T := columnScale cap
  let E := fun k : ℕ => (B + 1) * T ^ k
  let a := ofPolynomial p
  let b := ofPolynomial g
  let t := tags.tags
  let sf := a.squarefree t.rootDegree t.derivativeDegree t.repeatedDegree
  let left := a.tarskiFirst b t
  let v := left.derivative.mul b
  let right := a.tarskiSecond b t
  have hT : 2 ≤ T := by unfold T columnScale; omega
  have hTcap : cap + 1 ≤ T := by unfold T columnScale; omega
  have hE (k : ℕ) : 1 ≤ E k := Nat.mul_pos (Nat.succ_pos B) (Nat.pow_pos (by omega))
  have hMono {k l : ℕ} (h : k ≤ l) : E k ≤ E l :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h)
  have hStep (k l : ℕ) : E k * T ^ l = E (k + l) := by
    dsimp only [E]
    rw [pow_add, Nat.mul_assoc]
  have raise {r : SymbolicSturmRow R} {k l : ℕ} (hr : r.FitsWeight D (2 ^ E k)) (h : k ≤ l) :
      r.FitsWeight D (2 ^ E l) :=
    hr.mono (Nat.pow_le_pow_right (by decide) (hMono h))
  have hAdd (k : ℕ) : E k + E k ≤ E (k + 1) := by
    rw [← hStep, pow_one, ← Nat.mul_two]
    exact Nat.mul_le_mul_left _ hT
  have hDeriv {r : SymbolicSturmRow R} {k : ℕ} (hr : r.FitsWeight D (2 ^ E k))
      (hd : r.numerator.natDegree < cap) : r.derivative.FitsWeight D (2 ^ E (k + 1)) := by
    apply hr.derivative.mono
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    calc
      _ ≤ cap + E k := Nat.add_le_add_right hd.le _
      _ ≤ E k * cap + E k := Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (hE k)) _
      _ = E k * (cap + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ E (k + 1) := by rw [← hStep, pow_one]; exact Nat.mul_le_mul_left _ hTcap
  have ha : a.FitsWeight D (2 ^ E 0) := ofPolynomial_fitsExponent D p
    ((show WithinExponent B _ from hp).mono (by simp [E]))
  have hb : b.FitsWeight D (2 ^ E 0) := ofPolynomial_fitsExponent D g
    ((show WithinExponent B _ from hg).mono (by simp [E]))
  have hd : max p.natDegree g.natDegree < cap := max_lt hpd hgd
  have had : a.derivative.FitsWeight D (2 ^ E 1) :=
    hDeriv ha ((le_max_left p.natDegree g.natDegree).trans_lt hd)
  have hsf : sf.FitsWeight D (2 ^ E 5) := by
    have h := removeCommon_fitsExponent (hE 1) (raise ha (by decide : 0 ≤ 1)) had
      (tags.1 0) (tags.1 1) (tags.1 2)
    change sf.FitsWeight D (2 ^ (E 1 * T ^ 4)) at h
    rwa [hStep] at h
  have hl : left.FitsWeight D (2 ^ E 9) := by
    have h := removeCommon_fitsExponent (hE 5) hsf (raise hb (by decide : 0 ≤ 5))
      (tags.1 3) (tags.1 4) (tags.1 5)
    change left.FitsWeight D (2 ^ (E 5 * T ^ 4)) at h
    rwa [hStep] at h
  have hldegree : left.numerator.natDegree < cap :=
    (removeCommon_numerator_degree sf b t.squarefreeDegree t.testDegree t.commonDegree).trans_lt
      (tags.1 3).isLt
  have hld : left.derivative.FitsWeight D (2 ^ E 10) := hDeriv hl hldegree
  have hv : v.FitsWeight D (2 ^ E 11) := by
    apply (hld.mul hb).mono
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) ((Nat.add_le_add_left (hMono (by decide : 0 ≤ 10))
      _).trans (hAdd 10))
  have hr : right.FitsWeight D (2 ^ E 13) := by
    change (left.reduceTest b (tags.1 7).val (tags.1 6).val tags.2).FitsWeight D _
    unfold reduceTest
    split
    · apply ofPolynomial_fitsExponent
      rw [D.polyCoefficients.weight_zero]
      exact Nat.zero_le _
    · have h := remainder_fitsExponent (hE 11) hv (raise hl (by decide : 9 ≤ 11))
        (tags.1 7) (tags.1 6)
      change (v.remainder left (tags.1 7).val (tags.1 6).val).FitsWeight D (2 ^ (E 11 * T ^ 2)) at h
      rwa [hStep] at h
  have coeff {r : SymbolicSturmRow R} {k : ℕ} (h : k ≤ 18)
      (hr : r.FitsWeight D (2 ^ E k)) (j : ℕ) :
      WithinExponent (E 18) (D.weight (r.numerator.coeff j)) :=
    ((show WithinExponent (E k) _ from hr.1).mono (hMono h)).narrow (D.polyWeight_coeff_le _ _)
  have sign {r : SymbolicSturmRow R} (hr : r.FitsWeight D (2 ^ E 13)) (j : ℕ) :
      WithinExponent (E 18) (D.weight (r.coefficientSign j)) := by
    have base : WithinExponent (E 13) (2 ^ E 13) := le_rfl
    apply ((base.pow 2).narrow (coefficientSign_weight_le hr j)).mono
    rw [Nat.mul_two]
    exact (hAdd 13).trans (hMono (by decide : 14 ≤ 18))
  have frame {x : ℕ} (h : WithinExponent (E 13 * T ^ 2) x) : WithinExponent (E 18) x := by
    rw [hStep] at h
    exact h.mono (hMono (by decide : 15 ≤ 18))
  change WithinExponent (E 18) _
  fin_cases kind
  · exact coeff (by decide : 0 ≤ 18) ha _
  · exact coeff (by decide : 1 ≤ 18) had _
  · exact coeff (by decide : 0 ≤ 18) hb _
  · exact frame (commonFactor_fitsExponent (hE 13) (raise ha (by decide : 0 ≤ 13))
      (raise had (by decide : 1 ≤ 13)) (tags.1 0) (tags.1 1) (position 0) flag)
  · exact coeff (by decide : 5 ≤ 18) hsf _
  · exact frame (commonFactor_fitsExponent (hE 13) (raise hsf (by decide : 5 ≤ 13))
      (raise hb (by decide : 0 ≤ 13)) (tags.1 3) (tags.1 4) (position 0) flag)
  · exact coeff (by decide : 9 ≤ 18) hl _
  · exact coeff (by decide : 11 ≤ 18) hv _
  · exact coeff (by decide : 13 ≤ 18) hr _
  · exact frame (pivot_fitsExponent (hE 13) (raise hl (by decide : 9 ≤ 13)) hr
      (arm 0) (arm 1) (position 0))
  · exact sign (raise hl (by decide : 9 ≤ 13)) _
  · exact sign hr _
  · have h := localTest_fitsExponent (hE 13) (raise hl (by decide : 9 ≤ 13)) hr
      (arm 0) (arm 1) (position 0) (position 1) (position 2)
    change WithinExponent (E 13 * T ^ 5) _ at h
    rwa [hStep] at h

end PolynomialSystems
