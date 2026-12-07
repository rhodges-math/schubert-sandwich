import SchubertSandwich.LinearProgramming.Matrix.RowReductionNormal
import SchubertSandwich.LinearProgramming.Matrix.InverseWidth

/-!
# Word bounds for deterministic normal numerators

The singular branch uses Gram-prefix borders with the same entry and determinant bounds
as rational inversion. Thus the existing inverse working width covers both branches.
-/

open Matrix

namespace LinearProgramming

/-- Row Gram entries obey the same bound as column Gram entries. -/
theorem abs_rowGram_le {B : ℕ → ℕ → ℤ} {d U : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (U : ℤ)) {i j : ℕ}
    (hi : i < d) (hj : j < d) : |gram B d i j| ≤ (d : ℤ) * (U : ℤ) ^ 2 := by
  have htranspose : ∀ a < d, ∀ b < d, |B b a| ≤ (U : ℤ) :=
    fun a ha b hb => hB b hb a ha
  exact abs_inverseGram_le htranspose hi hj

/-- Every active row Gram entry fits the uniform inverse entry bound. -/
theorem abs_rowGram_le_inverseEntryBound {B : ℕ → ℕ → ℤ} {d U : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (U : ℤ)) {i j : ℕ}
    (hi : i < d) (hj : j < d) : |gram B d i j| ≤ (inverseEntryBound d U : ℤ) := by
  apply (abs_rowGram_le hB hi hj).trans
  unfold inverseEntryBound
  exact_mod_cast (le_max_right 1 (d * U ^ 2))

/-- All entries of a first-free border fit the existing inverse entry bound. -/
theorem abs_rowRelationBorder_le {B : ℕ → ℕ → ℤ} {d U k : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (U : ℤ)) (hk : k < d) (i : ℕ) :
    ∀ a < d + 1, ∀ b < d + 1,
      |rowRelationBorder B d k i a b| ≤ (inverseEntryBound d U : ℤ) := by
  have hone : (1 : ℤ) ≤ inverseEntryBound d U := by
    unfold inverseEntryBound
    exact_mod_cast (le_max_left 1 (d * U ^ 2))
  have hzero : (0 : ℤ) ≤ inverseEntryBound d U := zero_le_one.trans hone
  intro a _ b _
  unfold rowRelationBorder
  split_ifs
  all_goals try simp only [abs_zero, abs_one]
  all_goals first
    | exact hone
    | exact hzero
    | apply abs_rowGram_le_inverseEntryBound hB <;> omega

/-- Each leading prefix of a relation border is the original Gram prefix. -/
theorem rowRelationBorder_leadMinor {R : Type*} [CommRing R]
    (B : ℕ → ℕ → R) (d k i l : ℕ) (hl : l ≤ k) :
    leadMinor (rowRelationBorder B d k i) l = leadMinor (gram B d) l := by
  change (Matrix.of fun a b : Fin l => rowRelationBorder B d k i a b).det =
    (Matrix.of fun a b : Fin l => gram B d a b).det
  congr 1
  ext a b
  have ha : a.val < k := lt_of_lt_of_le a.isLt hl
  have hb : b.val < k := lt_of_lt_of_le b.isLt hl
  simp only [Matrix.of_apply, rowRelationBorder, ite_eq_left ha, ite_eq_left hb]

/-- Every first-free numerator has the same minor bound as the inverse cofactors. -/
theorem rowRelationNumerator_abs_le {B : ℕ → ℕ → ℤ} {d U k : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (U : ℤ)) (hk : k < d) (i : ℕ) :
    |rowRelationNumerator B d k i| ≤ (inverseMinorBound d U : ℤ) := by
  unfold rowRelationNumerator
  split_ifs
  · exact abs_leadMinor_le_minorBound (by omega : k + 1 ≤ d + 1)
      (abs_rowRelationBorder_le hB hk i)
  · rw [← rowRelationBorder_leadMinor B d k 0 k le_rfl]
    exact abs_leadMinor_le_minorBound (by omega : k ≤ d + 1)
      (abs_rowRelationBorder_le hB hk 0)
  · simpa only [abs_zero] using (show (0 : ℤ) ≤ inverseMinorBound d U by positivity)

/-- Both branches of the computed normal obey the common inverse-numerator power budget. -/
theorem slabNormalNumerator_abs_le {B : ℕ → ℕ → ℤ} {d u v : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (i : ℕ) :
    |slabNormalNumerator B d D i| ≤ (2 : ℤ) ^ (v + d + inverseMinorExp d u + u) := by
  unfold slabNormalNumerator
  split_ifs with hi hdet
  · have hd : 0 < d := by omega
    have hk := firstDependentRow_lt_of_det_eq_zero hd hdet
    have hBNat : ∀ a < d, ∀ b < d, |B a b| ≤ ((2 ^ u : ℕ) : ℤ) := by
      intro a ha b hb
      exact_mod_cast hB a ha b hb
    calc
      |rowRelationNumerator B d (firstDependentRow B d) i| ≤
          (inverseMinorBound d (2 ^ u) : ℤ) := rowRelationNumerator_abs_le hBNat hk i
      _ ≤ (2 : ℤ) ^ inverseMinorExp d u := by
        exact_mod_cast inverseMinorBound_le_two_pow d u
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  · cases hindex : firstMaxIndex (fun a : Fin d => inverseRowSum B d D a) with
    | none => simp only [Option.elim_none, abs_zero]; positivity
    | some j =>
      simp only [Option.elim_some]
      exact abs_inverseNum_le_two_pow hB D hD j hi
  · simp only [abs_zero]
    positivity

/-- The existing inverse width also fits every computed normal numerator. -/
theorem slabNormalNumerator_fits {B : ℕ → ℕ → ℤ} {d u v W : ℕ}
    (hB : ∀ a < d, ∀ b < d, |B a b| ≤ (2 : ℤ) ^ u) (D : ℤ)
    (hD : |D| ≤ (2 : ℤ) ^ v) (hW : inverseWordWidth d u v ≤ W) (i : ℕ) :
    Fits W (slabNormalNumerator B d D i) := by
  apply fits_of_abs_le_two_pow (slabNormalNumerator_abs_le hB D hD i)
  unfold inverseWordWidth at hW
  omega

end LinearProgramming
