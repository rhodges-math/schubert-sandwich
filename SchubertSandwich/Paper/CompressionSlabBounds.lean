import SchubertSandwich.Paper.CompressionSlabData
import SchubertSandwich.LinearProgramming.Matrix.InverseTestBounds
import SchubertSandwich.LinearProgramming.Words.Bounds

/-! # Polynomial binary budgets for homogeneous slab data

One polynomial exponent covers the inverse and normal rows, their finite actions and the
cleared interval endpoints. A larger signed width also certifies the finite comparisons.
-/

namespace Sandwich

open CubeCovers Complexity LinearProgramming

/-- A common binary magnitude exponent for homogeneous slab fields and case comparisons. -/
def compressionSlabMagnitude (d A : ℕ) : ℕ := 8 * (d + inverseMinorExp d A + A + 1)

/-- A signed working width covering all slab fields and bounded maximum comparisons. -/
def compressionSlabWidth (d A : ℕ) : ℕ := 8 * compressionSlabMagnitude d A + 16

/-- The homogeneous slab magnitude budget is polynomial-time from unary dimensions and budgets. -/
theorem compressionSlabMagnitude_unary {D A : List Bool → ℕ}
    (hD : UnaryFn D) (hA : UnaryFn A) : UnaryFn fun z => compressionSlabMagnitude (D z) (A z) :=
  (UnaryFn.const 8).mul (((hD.add (inverseMinorExp_unary hD hA)).add hA).add (UnaryFn.const 1))

/-- The homogeneous slab working width is polynomial-time from the same unary parameters. -/
theorem compressionSlabWidth_unary {D A : List Bool → ℕ} (hD : UnaryFn D) (hA : UnaryFn A) :
    UnaryFn fun z => compressionSlabWidth (D z) (A z) :=
  ((UnaryFn.const 8).mul (compressionSlabMagnitude_unary hD hA)).add (UnaryFn.const 16)

/-- The slab width covers the existing inverse working width. -/
theorem compressionSlabWidth_inverse (d A : ℕ) :
    inverseWordWidth d A A ≤ compressionSlabWidth d A := by
  unfold compressionSlabWidth compressionSlabMagnitude inverseWordWidth
  omega

/-- The slab width covers all cleared inverse-test comparisons at the common input exponent. -/
theorem compressionSlabWidth_tests (d A : ℕ) :
    inverseTestWidth d A A A A A A A ≤ compressionSlabWidth d A := by
  unfold inverseTestWidth inverseWordWidth compressionSlabWidth compressionSlabMagnitude
  omega

private theorem slab_sum_abs_bound {f : ℕ → ℤ} {d E : ℕ}
    (hf : ∀ i < d, |f i| ≤ (2 : ℤ) ^ E) :
    |∑ i ∈ Finset.range d, f i| ≤ (2 : ℤ) ^ (E + d) := by
  have hd : (d : ℤ) ≤ (2 : ℤ) ^ d := by exact_mod_cast Nat.le_of_lt d.lt_two_pow_self
  calc
    _ ≤ ∑ i ∈ Finset.range d, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range d, (2 : ℤ) ^ E :=
      Finset.sum_le_sum fun i hi => hf i (Finset.mem_range.mp hi)
    _ = (d : ℤ) * (2 : ℤ) ^ E := by simp
    _ ≤ (2 : ℤ) ^ d * (2 : ℤ) ^ E := mul_le_mul_of_nonneg_right hd (by positivity)
    _ = _ := by rw [← pow_add]; congr 1; omega

private theorem slab_bound_raise {x : ℤ} {e d A : ℕ}
    (hx : |x| ≤ (2 : ℤ) ^ e) (he : e ≤ compressionSlabMagnitude d A) :
    |x| ≤ (2 : ℤ) ^ compressionSlabMagnitude d A :=
  hx.trans (pow_le_pow_right₀ (by norm_num) he)

/-- The maximum inverse-row numerator keeps the ordinary inverse-row binary budget. -/
theorem compressionInverseRowMax_abs_le {B : ℕ → ℕ → ℤ} {d A : ℕ} {D : ℤ}
    (hB : ∀ i < d, ∀ j < d, |B i j| ≤ (2 : ℤ) ^ A) (hD : |D| ≤ (2 : ℤ) ^ A) :
    |compressionInverseRowMax B d D| ≤ (2 : ℤ) ^ (2 * A + 2 * d + inverseMinorExp d A) := by
  simpa only [compressionInverseRowMax, show A + 2 * d + inverseMinorExp d A + A =
    2 * A + 2 * d + inverseMinorExp d A by omega] using
    safeInverseRowSum_abs_le hB D hD (argmaxIdx (safeInverseRowSum B d D) d)

private theorem compressionNormalAction_power {B : ℕ → ℕ → ℤ} {d A : ℕ} {D : ℤ}
    (hB : ∀ i < d, ∀ j < d, |B i j| ≤ (2 : ℤ) ^ A) (hD : |D| ≤ (2 : ℤ) ^ A) (j : ℕ) :
    |compressionNormalAction B d D j| ≤ (2 : ℤ) ^ (3 * A + 2 * d + inverseMinorExp d A) := by
  unfold compressionNormalAction
  split_ifs with hj
  · unfold slabDot
    have hb := slab_sum_abs_bound (d := d) (fun i hi =>
      abs_mul_le_two_pow (slabNormalNumerator_abs_le hB D hD i) (hB i hi j hj))
    convert hb using 1
    congr 1
    omega
  · simp only [abs_zero]
    positivity

/-- Every total homogeneous row coefficient obeys the common slab magnitude budget. -/
theorem compressionSlabRow_abs_le {B : ℕ → ℕ → ℤ} {d A : ℕ} {D : ℤ}
    (hB : ∀ i < d, ∀ j < d, |B i j| ≤ (2 : ℤ) ^ A) (hD : |D| ≤ (2 : ℤ) ^ A)
    (caseTag row : ℕ) (negative : Bool) (i : ℕ) :
    |compressionSlabRow B d D caseTag row negative i| ≤
      (2 : ℤ) ^ compressionSlabMagnitude d A := by
  unfold compressionSlabRow
  split_ifs
  · apply slab_bound_raise (abs_mul_le_two_pow hD (slabNormalNumerator_abs_le hB D hD i))
    unfold compressionSlabMagnitude
    omega
  · rw [abs_neg]
    apply slab_bound_raise (safeInverseNum_abs_le hB D hD row i)
    unfold compressionSlabMagnitude
    omega
  · apply slab_bound_raise (safeInverseNum_abs_le hB D hD row i)
    unfold compressionSlabMagnitude
    omega

/-- Every normal-column action obeys the common slab magnitude budget. -/
theorem compressionNormalAction_abs_le {B : ℕ → ℕ → ℤ} {d A : ℕ} {D : ℤ}
    (hB : ∀ i < d, ∀ j < d, |B i j| ≤ (2 : ℤ) ^ A) (hD : |D| ≤ (2 : ℤ) ^ A) (j : ℕ) :
    |compressionNormalAction B d D j| ≤ (2 : ℤ) ^ compressionSlabMagnitude d A := by
  apply slab_bound_raise (compressionNormalAction_power hB hD j)
  unfold compressionSlabMagnitude
  omega

/-- The cleared bad-case tolerance obeys the common slab magnitude budget. -/
theorem compressionSlabBadRhs_abs_le {B : ℕ → ℕ → ℤ} {d A : ℕ} {D R E : ℤ}
    (hB : ∀ i < d, ∀ j < d, |B i j| ≤ (2 : ℤ) ^ A) (hD : |D| ≤ (2 : ℤ) ^ A)
    (hR : |R| ≤ (2 : ℤ) ^ A) (hE : |E| ≤ (2 : ℤ) ^ A) :
    |compressionSlabBadRhs B d D R E| ≤ (2 : ℤ) ^ compressionSlabMagnitude d A := by
  have hnorm := slab_sum_abs_bound (d := d) (fun i _ =>
    show abs (abs (slabNormalNumerator B d D i)) ≤ (2 : ℤ) ^ (A + d + inverseMinorExp d A + A) by
      simpa only [abs_abs] using slabNormalNumerator_abs_le hB D hD i)
  have haction := slab_sum_abs_bound (d := d) (fun j _ =>
    show abs (abs (compressionNormalAction B d D j)) ≤
      (2 : ℤ) ^ (3 * A + 2 * d + inverseMinorExp d A) by
      simpa only [abs_abs] using compressionNormalAction_power hB hD j)
  apply slab_bound_raise (abs_add_le_two_pow (abs_mul_le_two_pow hR haction)
    (abs_mul_le_two_pow (abs_mul_le_two_pow hE hD) hnorm))
  unfold compressionSlabMagnitude
  omega

/-- The common ambient integer radius obeys the same binary magnitude budget. -/
theorem compressionSlabRadius_abs_le {d A : ℕ} {K R : ℤ}
    (hK : |K| ≤ (2 : ℤ) ^ A) (hR : |R| ≤ (2 : ℤ) ^ A) :
    |compressionSlabRadius K R| ≤ (2 : ℤ) ^ compressionSlabMagnitude d A := by
  have hone : |(1 : ℤ)| ≤ (2 : ℤ) ^ 0 := by norm_num
  have htwo : |(2 : ℤ)| ≤ (2 : ℤ) ^ 1 := by norm_num
  apply slab_bound_raise (abs_mul_le_two_pow (abs_mul_le_two_pow htwo
    (abs_add_le_two_pow hK hone)) hR)
  unfold compressionSlabMagnitude
  omega

/-- Any field inside the common magnitude budget fits the signed working width. -/
theorem compressionSlab_fits {x : ℤ} {d A W : ℕ}
    (hx : |x| ≤ (2 : ℤ) ^ compressionSlabMagnitude d A) (hW : compressionSlabWidth d A ≤ W) :
    Fits W x := by
  apply fits_of_abs_le_two_pow hx
  unfold compressionSlabWidth at hW
  omega

/-- Every selected upper endpoint obeys the common slab magnitude budget. -/
theorem compressionSlabUpper_abs_le {B : ℕ → ℕ → ℤ} {d A : ℕ} {D R E : ℤ}
    (hB : ∀ i < d, ∀ j < d, |B i j| ≤ (2 : ℤ) ^ A) (hD : |D| ≤ (2 : ℤ) ^ A)
    (hR : |R| ≤ (2 : ℤ) ^ A) (hE : |E| ≤ (2 : ℤ) ^ A) (caseTag : ℕ) :
    |compressionSlabUpper B d D R E caseTag| ≤ (2 : ℤ) ^ compressionSlabMagnitude d A := by
  unfold compressionSlabUpper
  split_ifs
  · exact compressionSlabBadRhs_abs_le hB hD hR hE
  · apply slab_bound_raise (abs_add_le_two_pow (abs_mul_le_two_pow (safeInverseDen_abs_le hB) hR)
      (abs_mul_le_two_pow (compressionInverseRowMax_abs_le hB hD) hE))
    unfold compressionSlabMagnitude
    omega

/-- Every selected lower endpoint obeys the common slab magnitude budget. -/
theorem compressionSlabLower_abs_le {B : ℕ → ℕ → ℤ} {d A : ℕ} {D R E : ℤ}
    (hB : ∀ i < d, ∀ j < d, |B i j| ≤ (2 : ℤ) ^ A) (hD : |D| ≤ (2 : ℤ) ^ A)
    (hR : |R| ≤ (2 : ℤ) ^ A) (hE : |E| ≤ (2 : ℤ) ^ A) (caseTag : ℕ) :
    |compressionSlabLower B d D R E caseTag| ≤ (2 : ℤ) ^ compressionSlabMagnitude d A := by
  have htwo : |(2 : ℤ)| ≤ (2 : ℤ) ^ 1 := by norm_num
  unfold compressionSlabLower
  split_ifs
  · rw [abs_neg]
    exact compressionSlabBadRhs_abs_le hB hD hR hE
  · apply slab_bound_raise (abs_sub_le_two_pow (abs_mul_le_two_pow (safeInverseDen_abs_le hB) hR)
      (abs_mul_le_two_pow (abs_mul_le_two_pow htwo (compressionInverseRowMax_abs_le hB hD)) hE))
    unfold compressionSlabMagnitude
    omega
  · rw [abs_neg]
    apply slab_bound_raise (abs_add_le_two_pow (abs_mul_le_two_pow (safeInverseDen_abs_le hB) hR)
      (abs_mul_le_two_pow (compressionInverseRowMax_abs_le hB hD) hE))
    unfold compressionSlabMagnitude
    omega

/-- The cleared small-case comparison difference fits the same magnitude exponent. -/
theorem compressionSlabCaseDifference_abs_le {B : ℕ → ℕ → ℤ} {d A : ℕ} {D R : ℤ}
    (hB : ∀ i < d, ∀ j < d, |B i j| ≤ (2 : ℤ) ^ A) (hD : |D| ≤ (2 : ℤ) ^ A)
    (hR : |R| ≤ (2 : ℤ) ^ A) :
    |(compressionInverseRowMax B d D) ^ 2 * (2 * R) - (safeInverseDen B d) ^ 2 * D| ≤
      (2 : ℤ) ^ compressionSlabMagnitude d A := by
  have htwo : |(2 : ℤ)| ≤ (2 : ℤ) ^ 1 := by norm_num
  have hmax := compressionInverseRowMax_abs_le hB hD
  have hden := safeInverseDen_abs_le hB
  rw [pow_two, pow_two]
  apply slab_bound_raise (abs_sub_le_two_pow
    (abs_mul_le_two_pow (abs_mul_le_two_pow hmax hmax) (abs_mul_le_two_pow htwo hR))
    (abs_mul_le_two_pow (abs_mul_le_two_pow hden hden) hD))
  unfold compressionSlabMagnitude
  omega

end Sandwich
