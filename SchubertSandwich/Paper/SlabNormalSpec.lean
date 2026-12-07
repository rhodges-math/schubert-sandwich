import SchubertSandwich.LinearProgramming.Matrix.RowReductionScaleFP
import SchubertSandwich.LinearProgramming.Matrix.RowReductionUniqueness
import SchubertSandwich.LinearProgramming.Matrix.RowReductionBounds
import SchubertSandwich.Paper.CubePredicates

/-! # Deterministic normalized slab row

The first free-coordinate kernel relation and the first maximal inverse row determine one
rational normal. Integer bordered determinants compute its exact numerator and normalization
denominator in polynomial time.
-/

namespace Sandwich

open LinearProgramming Complexity Matrix

/-- The prescribed row choice, its unit normalization, bad-row bound and exact runtime. -/
theorem slabNormal_spec :
  (∀ (d : ℕ) (_hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℚ),
    ‖fun i => (LinearProgramming.slabNormal A i : ℝ)‖ = 1 ∧
    (∀ i, |LinearProgramming.slabNormal A i| ≤ 1) ∧
    (∃ i, |LinearProgramming.slabNormal A i| = 1) ∧
    (A.det = 0 →
      let B := matrixEntry A
      let k := firstDependentRow B d
      let v := firstFreeVector B d
      ∃ hk : k < d,
        (∀ l ≤ k, leadMinor (gram B d) l ≠ 0) ∧ v ᵥ* A = 0 ∧
        v ⟨k, hk⟩ = 1 ∧ (∀ i, k < i.val → v i = 0) ∧
        (∀ w : Fin d → ℚ, w ᵥ* A = 0 → w ⟨k, hk⟩ = 1 →
          (∀ i, k < i.val → w i = 0) → w = v) ∧
        ∀ i, LinearProgramming.slabNormal A i = v i / rowMaxAbs v) ∧
    (A.det ≠ 0 → ∃ j : Fin d,
      firstMaxIndex (fun i => ∑ k, |A⁻¹ i k|) = some j ∧
      (∀ i, (∑ k, |A⁻¹ i k|) ≤ ∑ k, |A⁻¹ j k|) ∧
      (∀ i, (∀ k, (∑ l, |A⁻¹ k l|) ≤ ∑ l, |A⁻¹ i l|) → j ≤ i) ∧
      ∀ i, LinearProgramming.slabNormal A i = A⁻¹ j i / rowMaxAbs (A⁻¹ j)) ∧
    ∀ σ : ℚ, 0 ≤ σ →
      (A.det = 0 ∨ ¬∀ i, (∑ j, |A⁻¹ i j|) * σ ≤ 1 / 4) →
      (∑ j, |(LinearProgramming.slabNormal A ᵥ* A) j|) ≤ 4 * d * σ) ∧
  (∀ (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ), 0 < d → 0 < D →
    0 < slabNormalScale B d D ∧
    ∀ i : Fin d,
      LinearProgramming.slabNormal (Matrix.of fun a b : Fin d => (B a b : ℚ) / (D : ℚ)) i =
        (slabNormalNumerator B d D i : ℚ) / (slabNormalScale B d D : ℚ)) ∧
  (∀ (W Dim U V I : List Bool → ℕ) (Scale : List Bool → ℤ)
      (B : List Bool → ℕ → ℕ → ℤ) (X : List Bool → List Bool),
    UnaryFn W → UnaryFn Dim → UnaryFn I → WordFn W Scale →
    (∀ z, |Scale z| ≤ (2 : ℤ) ^ V z) → X ∈ FP →
    (∀ z, X z = matStr (W z) (B z) (Dim z) (Dim z)) →
    (∀ z a, a < Dim z → ∀ b, b < Dim z → |B z a b| ≤ (2 : ℤ) ^ U z) →
    (∀ z, inverseWordWidth (Dim z) (U z) (V z) ≤ W z) →
    (WordFn W fun z => slabNormalNumerator (B z) (Dim z) (Scale z) (I z)) ∧
    (WordFn W fun z => slabNormalScale (B z) (Dim z) (Scale z))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd A
    refine ⟨norm_slabNormal_cast A hd, abs_slabNormal_le_one A hd,
      exists_abs_slabNormal_eq_one A hd, ?_, ?_, ?_⟩
    · intro hdet
      dsimp only
      have hdetB : (Matrix.of fun i j : Fin d => matrixEntry A i j).det = 0 := by
        rw [of_matrixEntry]
        exact hdet
      have hk := firstDependentRow_lt_of_det_eq_zero hd hdetB
      refine ⟨hk, ?_, ?_, firstFreeVector_first hk, ?_, ?_, ?_⟩
      · intro l hl
        exact firstDependentRow_prefix_ne_zero (matrixEntry A) d hl
      · simpa only [of_matrixEntry] using firstFreeVector_vecMul_eq_zero hd hdetB
      · intro i hi
        exact firstFreeVector_eq_zero_of_lt hi
      · intro v hkernel hfirst hafter
        exact firstFreeVector_unique hd hdetB v
          (by simpa only [of_matrixEntry] using hkernel) hfirst hafter
      · intro i
        simp only [slabNormal, slabVector, ite_eq_left hdet]
    · intro hdet
      obtain ⟨j, hj⟩ := exists_firstMaxIndex (fun i => ∑ k, |A⁻¹ i k|) hd
      refine ⟨j, hj, firstMaxIndex_max hj, fun i hi => firstMaxIndex_le hj i hi, ?_⟩
      intro i
      simp only [slabNormal, slabVector, ite_eq_right hdet, hj, Option.elim_some]
    · intro σ hσ hbad
      exact slabNormal_bad_row_bound A hd σ hσ hbad
  · intro B d D hd hD
    exact ⟨slabNormalScale_pos B d D hd hD,
      fun i => slabNormal_eq_num_div_scale B d D hd hD i⟩
  · intro W Dim U V I Scale B X hW hd hi hScale hScaleBound hX hrep hB hwidth
    exact ⟨slabNormalNumerator_wordFn hW hd hi hScale hScaleBound hX hrep hB hwidth,
      slabNormalScale_wordFn hW hd hScale hScaleBound hX hrep hB hwidth⟩

end Sandwich
