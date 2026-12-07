import SchubertSandwich.LinearProgramming.Matrix.RowReductionNormal
import SchubertSandwich.LinearProgramming.Matrix.RowReductionScaling

/-!
# Integer representations of normalized rows

The maximum absolute integer numerator supplies a positive common denominator for a
nonzero row. A positive common factor cancels from the normalized rational row.
-/

open Matrix
open scoped BigOperators

namespace LinearProgramming

/-- Rational absolute maxima agree with the finite maximum of integer absolute values. -/
theorem rowMaxAbs_intCast_eq {d : ℕ} (v : Fin d → ℤ) :
    rowMaxAbs (fun i => (v i : ℚ)) =
      (((Finset.univ : Finset (Fin d)).sup (fun i => (v i).natAbs) : ℕ) : ℚ) := by
  cases d with
  | zero =>
    have hzero : (fun i : Fin 0 => (v i : ℚ)) = 0 := funext fun i => Fin.elim0 i
    rw [hzero, (rowMaxAbs_eq_zero_iff _).mpr rfl]
    simp
  | succ n =>
    obtain ⟨i, hi⟩ := exists_firstMaxIndex (fun j => |(v j : ℚ)|) (by omega)
    have hmax (j : Fin (n + 1)) : (v j).natAbs ≤ (v i).natAbs := by
      have hq := firstMaxIndex_max hi j
      have hz : |v j| ≤ |v i| := by exact_mod_cast hq
      rw [← Int.natCast_natAbs (v j), ← Int.natCast_natAbs (v i)] at hz
      exact_mod_cast hz
    have hsup : (Finset.univ : Finset (Fin (n + 1))).sup (fun j => (v j).natAbs) =
        (v i).natAbs :=
      le_antisymm (Finset.sup_le fun j _ => hmax j)
        (Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i))
    rw [rowMaxAbs_eq_of_firstMaxIndex hi, hsup]
    have hcast := congrArg (fun z : ℤ => (z : ℚ)) (Int.natCast_natAbs (v i))
    simpa only [Int.cast_natCast, Int.cast_abs] using hcast.symm

/-- Normalizing cancels any positive common factor in an integer representation. -/
theorem div_rowMaxAbs_eq_integer_ratio {d : ℕ} (L : Fin d → ℤ) (v : Fin d → ℚ)
    {m : ℚ} (hm : 0 < m) (hL : ∀ i, (L i : ℚ) = m * v i) (i : Fin d) :
    v i / rowMaxAbs v = (L i : ℚ) /
      (((Finset.univ : Finset (Fin d)).sup (fun j => (L j).natAbs) : ℕ) : ℚ) := by
  have hmax : (((Finset.univ : Finset (Fin d)).sup (fun j => (L j).natAbs) : ℕ) : ℚ) =
      m * rowMaxAbs v := by
    rw [← rowMaxAbs_intCast_eq]
    have hfun : (fun j => (L j : ℚ)) = fun j => m * v j := funext hL
    rw [hfun, rowMaxAbs_mul_pos v hm]
  rw [hL i, hmax]
  by_cases hscale : rowMaxAbs v = 0
  · simp only [hscale, mul_zero, div_zero]
  · field_simp [hm.ne', hscale]

/-- A nonzero active integer numerator makes the exact normalization scale positive. -/
theorem slabNormalScale_pos_of_ne_zero {B : ℕ → ℕ → ℤ} {d : ℕ} {D : ℤ} (i : Fin d)
    (hi : slabNormalNumerator B d D i ≠ 0) : 0 < slabNormalScale B d D := by
  have habs : 0 < |slabNormalNumerator B d D i| := abs_pos.mpr hi
  exact habs.trans_le (abs_slabNormalNumerator_le_scale B d D i)

/-- The integer normal numerators are a positive common multiple of the chosen row. -/
theorem slabNormalNumerator_positive_multiple (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ)
    (hd : 0 < d) (hD : 0 < D) :
    ∃ m : ℤ, 0 < m ∧ ∀ i : Fin d,
      (slabNormalNumerator B d D i : ℚ) = (m : ℚ) *
        slabVector (Matrix.of fun a b : Fin d => (B a b : ℚ) / (D : ℚ)) i := by
  let BI := Matrix.of fun a b : Fin d => B a b
  let BQ := Matrix.of fun a b : Fin d => (B a b : ℚ)
  let A := Matrix.of fun a b : Fin d => (B a b : ℚ) / (D : ℚ)
  have hDq : (0 : ℚ) < D := by exact_mod_cast hD
  have hDq' : (D : ℚ) ≠ 0 := hDq.ne'
  have hmap : BI.map (Int.cast : ℤ → ℚ) = BQ := by ext i j; rfl
  have hdetcast : ((BI.det : ℤ) : ℚ) = BQ.det := by
    have h := det_intCast BI
    rw [hmap] at h
    exact h
  have hA : A = (D : ℚ)⁻¹ • BQ := by
    ext i j
    simp only [A, BQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv]
    ring
  by_cases hB : BI.det = 0
  · have hB' : (Matrix.of fun a b : Fin d => B a b).det = 0 := hB
    have hBQ : BQ.det = 0 := by rw [← hdetcast, hB, Int.cast_zero]
    have hAdet : A.det = 0 := by rw [hA, Matrix.det_smul, hBQ, mul_zero]
    let k := firstDependentRow B d
    let m := leadMinor (gram B d) k
    have hm : 0 < m := firstFreeDen_pos B d
    have hmq : (0 : ℚ) < m := by exact_mod_cast hm
    have hNatA : (Matrix.of fun i j : Fin d => matrixEntry A i j).det = 0 := by
      have heq : (Matrix.of fun i j : Fin d => matrixEntry A i j) = A := by
        ext i j
        exact matrixEntry_fin A i j
      rw [heq]
      exact hAdet
    have hfree : firstFreeVector (matrixEntry A) d =
        firstFreeVector (fun a b => (B a b : ℚ)) d := by
      calc
        firstFreeVector (matrixEntry A) d =
            firstFreeVector (fun a b => (D : ℚ)⁻¹ * (B a b : ℚ)) d :=
          firstFreeVector_congr _ _ d hd (by
            intro i hi j hj
            simp only [matrixEntry, dite_eq_left hi, dite_eq_left hj, A, Matrix.of_apply,
              div_eq_mul_inv, mul_comm]) hNatA
        _ = firstFreeVector (fun a b => (B a b : ℚ)) d :=
          firstFreeVector_smul_eq hd hBQ (inv_ne_zero hDq')
    refine ⟨m, hm, ?_⟩
    intro i
    have hL : slabNormalNumerator B d D i = rowRelationNumerator B d k i := by
      simp only [slabNormalNumerator, ite_eq_left i.isLt, ite_eq_left hB', k]
    have hvec : slabVector A i = ((rowRelationNumerator B d k i : ℤ) : ℚ) / (m : ℚ) := by
      rw [slabVector, ite_eq_left hAdet, hfree, firstFreeVector_intCast_value]
    change (slabNormalNumerator B d D i : ℚ) = (m : ℚ) * slabVector A i
    rw [hL, hvec]
    field_simp [hmq.ne']
  · have hB' : (Matrix.of fun a b : Fin d => B a b).det ≠ 0 := hB
    have hBQ : BQ.det ≠ 0 := by rw [← hdetcast]; exact_mod_cast hB
    have hAdet : A.det ≠ 0 := by
      rw [hA, Matrix.det_smul]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hDq')) hBQ
    let m := inverseDen B d
    have hm : 0 < m := (inverseDen_pos_iff B d).mpr hB
    have hmq : (0 : ℚ) < m := by exact_mod_cast hm
    have hInv : A⁻¹ = Matrix.of fun a b : Fin d => (inverseNum B d D a b : ℚ) / (m : ℚ) :=
      inverse_div_eq B d D hD.ne' hB
    have hNum (i j : Fin d) : (inverseNum B d D i j : ℚ) = (m : ℚ) * A⁻¹ i j := by
      rw [hInv, Matrix.of_apply]
      field_simp [hmq.ne']
    have hrows (i : Fin d) : (inverseRowSum B d D i : ℚ) =
        (m : ℚ) * ∑ j, |A⁻¹ i j| := by
      simp only [inverseRowSum, Int.cast_sum, Int.cast_abs, hNum,
        abs_mul, abs_of_pos hmq, Finset.mul_sum]
    have hindex : firstMaxIndex (fun i : Fin d => inverseRowSum B d D i) =
        firstMaxIndex (fun i => ∑ j, |A⁻¹ i j|) := by
      calc
        firstMaxIndex (fun i : Fin d => inverseRowSum B d D i) =
            firstMaxIndex (fun i : Fin d => (inverseRowSum B d D i : ℚ)) := by
          apply firstMaxIndex_eq_of_order_iff
          intro i j
          exact Int.cast_le.symm
        _ = firstMaxIndex (fun i => (m : ℚ) * ∑ j, |A⁻¹ i j|) := by
          congr 1
          funext i
          exact hrows i
        _ = _ := firstMaxIndex_mul_pos _ hmq
    obtain ⟨i, hi⟩ := exists_firstMaxIndex (fun i => ∑ j, |A⁻¹ i j|) hd
    have hiselect := hindex.trans hi
    refine ⟨m, hm, ?_⟩
    intro j
    change (slabNormalNumerator B d D j : ℚ) = (m : ℚ) * slabVector A j
    simp only [slabNormalNumerator, ite_eq_left j.isLt, ite_eq_right hB',
      hiselect, Option.elim_some, slabVector, ite_eq_right hAdet, hi]
    exact hNum i j

/-- The exact integer normal scale is strictly positive in positive dimension. -/
theorem slabNormalScale_pos (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ)
    (hd : 0 < d) (hD : 0 < D) : 0 < slabNormalScale B d D := by
  obtain ⟨m, hm, hrep⟩ := slabNormalNumerator_positive_multiple B d D hd hD
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have hv := slabVector_ne_zero (Matrix.of fun a b : Fin d => (B a b : ℚ) / (D : ℚ)) hd
  by_contra hn
  have hzero : slabNormalScale B d D = 0 :=
    le_antisymm (le_of_not_gt hn) (slabNormalScale_nonneg B d D)
  have hLzero (i : Fin d) : slabNormalNumerator B d D i = 0 := by
    have hi := abs_slabNormalNumerator_le_scale B d D i
    rw [hzero] at hi
    exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))
  apply hv
  ext i
  have hi := hrep i
  rw [hLzero i, Int.cast_zero] at hi
  exact (mul_eq_zero.mp hi.symm).resolve_left hmq.ne'

/-- The generic rational normal is exactly its computed integer numerators over their scale. -/
theorem slabNormal_eq_num_div_scale (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ)
    (hd : 0 < d) (hD : 0 < D) (i : Fin d) :
    slabNormal (Matrix.of fun a b : Fin d => (B a b : ℚ) / (D : ℚ)) i =
      (slabNormalNumerator B d D i : ℚ) / (slabNormalScale B d D : ℚ) := by
  obtain ⟨m, hm, hrep⟩ := slabNormalNumerator_positive_multiple B d D hd hD
  have hmq : (0 : ℚ) < m := by exact_mod_cast hm
  have h := div_rowMaxAbs_eq_integer_ratio
    (fun j : Fin d => slabNormalNumerator B d D j)
    (slabVector (Matrix.of fun a b : Fin d => (B a b : ℚ) / (D : ℚ))) hmq hrep i
  simpa only [slabNormal, slabNormalScale, Int.cast_natCast] using h

end LinearProgramming
