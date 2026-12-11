import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.Star.Real

/-!
# Sylvester's criterion and a least-singular-value test

A real symmetric matrix is positive definite iff all its leading principal minors are positive
(`LinearProgramming.posDef_iff_leadingMinor_pos`, Sylvester's criterion). The leading principal
minor of order `i ≤ k` of `A : Matrix (Fin k) (Fin k) ℝ` is the determinant of
`A.submatrix (Fin.castLE hi) (Fin.castLE hi)`; the minor of order `0` is `1`.

The proof is by induction on `k`. Write the matrix as a block matrix whose top left block is the
leading principal submatrix of order `k` and whose bottom right block is `1 × 1`. If the top left
block is positive definite, then the determinant is the product of its determinant and of the
`1 × 1` Schur complement (`Matrix.det_fromBlocks₁₁`), so a positive determinant makes the Schur
complement positive. Then the whole matrix is positive semidefinite (`Matrix.PosDef.fromBlocks₁₁`)
with nonzero determinant, hence positive definite
(`LinearProgramming.posDef_of_toBlocks₁₁_of_det_pos`).

For a square real matrix `M` and `c ≥ 0`, some unit vector `z` has `‖M z‖ ≤ c` iff
`Mᵀ M - c² I` is not positive definite (`LinearProgramming.exists_unit_norm_le_iff_not_posDef`):
the quadratic form of `Mᵀ M - c² I` at `x` is `‖M x‖² - c² ‖x‖²`
(`LinearProgramming.dotProduct_gramSub_mulVec`). Combined with Sylvester's criterion this becomes
a test by leading principal minors
(`LinearProgramming.exists_small_image_iff_minor_nonpos`). The vectors live in
`EuclideanSpace ℝ (Fin d)` and `M` acts by `Matrix.toEuclideanLin M`, Mathlib's standard map
`z ↦ toLp 2 (M *ᵥ ofLp z)` (`Matrix.toLpLin_apply`), so that `‖·‖` is the Euclidean norm.

## Main results

* `LinearProgramming.posDef_iff_leadingMinor_pos`: Sylvester's criterion.
* `LinearProgramming.exists_unit_norm_le_iff_not_posDef`: the least-singular-value test.
* `LinearProgramming.exists_small_image_iff_minor_nonpos`: the two combined.
-/

namespace LinearProgramming

open Matrix

/-- A Hermitian real matrix with a `1 × 1` bottom right block, a positive definite top left block
and a positive determinant is positive definite. -/
theorem posDef_of_toBlocks₁₁_of_det_pos {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix (m ⊕ Fin 1) (m ⊕ Fin 1) ℝ) (hM : M.IsHermitian) (h₁₁ : M.toBlocks₁₁.PosDef)
    (hdet : 0 < M.det) : M.PosDef := by
  let _ := h₁₁.isUnit.invertible
  have hM' : M = fromBlocks M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₁₂ᴴ M.toBlocks₂₂ := by
    conv_lhs => rw [← fromBlocks_toBlocks M]
    congr 1
    ext i j
    simpa [toBlocks₂₁, toBlocks₁₂] using hM.apply (Sum.inl j) (Sum.inr i)
  set S := M.toBlocks₂₂ - M.toBlocks₁₂ᴴ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂ with hS
  have hdetM : M.det = M.toBlocks₁₁.det * S.det := by
    conv_lhs => rw [hM']
    rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  have hSdet : 0 < S.det := by
    rw [hdetM] at hdet
    exact pos_of_mul_pos_right hdet h₁₁.det_pos.le
  have hS00 : 0 < S 0 0 := by simpa [det_fin_one] using hSdet
  have hSherm : S.IsHermitian := by
    rw [hS, ← IsHermitian.fromBlocks₁₁ _ _ h₁₁.isHermitian, ← hM']
    exact hM
  have hSpsd : S.PosSemidef := by
    refine .of_dotProduct_mulVec_nonneg hSherm fun x => ?_
    have : star x ⬝ᵥ S *ᵥ x = S 0 0 * x 0 ^ 2 := by
      simp [dotProduct, mulVec]
      ring
    rw [this]
    positivity
  have hpsd : M.PosSemidef := by
    rw [hM']
    exact (h₁₁.fromBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₂).mpr hSpsd
  exact hpsd.posDef_iff_det_ne_zero.mpr hdet.ne'

/-- **Sylvester's criterion.** A real symmetric matrix is positive definite iff all its leading
principal minors are positive. The minor of order `0` is `1`. -/
theorem posDef_iff_leadingMinor_pos {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ i (hi : i ≤ k), 0 < (A.submatrix (Fin.castLE hi) (Fin.castLE hi)).det := by
  refine ⟨fun h i hi => (h.submatrix (Fin.castLE_injective hi)).det_pos, fun h => ?_⟩
  induction k with
  | zero =>
    exact .of_dotProduct_mulVec_pos hA fun x hx => absurd (Subsingleton.elim x 0) hx
  | succ k ih =>
    have hk : k ≤ k + 1 := Nat.le_succ k
    have h' := ih (A.submatrix (Fin.castLE hk) (Fin.castLE hk)) (hA.submatrix _) fun i hi => by
      simpa [submatrix_submatrix] using h i (hi.trans hk)
    let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
    have h₁₁ : (A.submatrix e e).toBlocks₁₁ = A.submatrix (Fin.castLE hk) (Fin.castLE hk) := by
      ext i j
      rfl
    have hdet : 0 < (A.submatrix e e).det := by
      rw [det_submatrix_equiv_self]
      simpa using h (k + 1) le_rfl
    have hM := posDef_of_toBlocks₁₁_of_det_pos _ (hA.submatrix e) (h₁₁ ▸ h') hdet
    simpa [submatrix_submatrix] using hM.submatrix e.symm.injective

/-- The quadratic form of `Mᵀ M - c² I` at `x` is `‖M x‖² - c² ‖x‖²`, with Euclidean norms. -/
theorem dotProduct_gramSub_mulVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (x : Fin d → ℝ) :
    star x ⬝ᵥ (Mᵀ * M - c ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x =
      ‖toEuclideanLin M (WithLp.toLp 2 x)‖ ^ 2 - c ^ 2 * ‖WithLp.toLp 2 x‖ ^ 2 := by
  have h : star x ⬝ᵥ (Mᵀ * M - c ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x =
      (M *ᵥ x) ⬝ᵥ (M *ᵥ x) - c ^ 2 * (x ⬝ᵥ x) := by
    rw [star_trivial, sub_mulVec, ← mulVec_mulVec, dotProduct_sub, dotProduct_mulVec,
      vecMul_transpose, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  rw [h, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, toLpLin_apply]
  simp [dotProduct, sq]

/-- The matrix `Mᵀ M - c² I` is symmetric. -/
theorem isHermitian_gramSub {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    (Mᵀ * M - c ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).IsHermitian := by
  simp [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul]

/-- **Least-singular-value test.** For `c ≥ 0`, some unit vector `z` has `‖M z‖ ≤ c` iff
`Mᵀ M - c² I` is not positive definite. Here `M` acts on `EuclideanSpace ℝ (Fin d)` by Mathlib's
`Matrix.toEuclideanLin M`, that is `z ↦ toLp 2 (M *ᵥ ofLp z)`, so both norms are Euclidean. For
`d = 0` both sides are false. -/
theorem exists_unit_norm_le_iff_not_posDef {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    (∃ z : EuclideanSpace ℝ (Fin d), ‖z‖ = 1 ∧ ‖toEuclideanLin M z‖ ≤ c) ↔
      ¬ (Mᵀ * M - c ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  constructor
  · rintro ⟨z, hz, hMz⟩ hpos
    have hx : z.ofLp ≠ 0 := by
      intro h0
      have : z = 0 := by simpa using congrArg (WithLp.toLp 2) h0
      simp [this] at hz
    have h := hpos.dotProduct_mulVec_pos hx
    rw [dotProduct_gramSub_mulVec] at h
    simp only [WithLp.toLp_ofLp, hz] at h
    nlinarith [norm_nonneg (toEuclideanLin M z)]
  · intro hpos
    rw [posDef_iff_dotProduct_mulVec] at hpos
    push Not at hpos
    obtain ⟨x, hx, hle⟩ := hpos (isHermitian_gramSub M c)
    rw [dotProduct_gramSub_mulVec] at hle
    set z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
    have hz : 0 < ‖z‖ := norm_pos_iff.mpr fun h => hx (by simpa [z] using congrArg WithLp.ofLp h)
    have hMz : ‖toEuclideanLin M z‖ ≤ c * ‖z‖ := by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp ?_
      rw [mul_pow]
      linarith
    refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz.ne']
    · rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ hz, mul_comm]
      exact hMz

/-- For `c ≥ 0`, some unit vector `z` has `‖M z‖ ≤ c` (with `M` acting by
`Matrix.toEuclideanLin M`) iff some leading principal minor of `Mᵀ M - c² I` is nonpositive. -/
theorem exists_small_image_iff_minor_nonpos {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) {c : ℝ} (hc : 0 ≤ c) :
    (∃ z : EuclideanSpace ℝ (Fin d), ‖z‖ = 1 ∧ ‖toEuclideanLin M z‖ ≤ c) ↔
      ∃ i, ∃ hi : i ≤ d, ((Mᵀ * M - c ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ)).submatrix
        (Fin.castLE hi) (Fin.castLE hi)).det ≤ 0 := by
  rw [exists_unit_norm_le_iff_not_posDef M hc,
    posDef_iff_leadingMinor_pos _ (isHermitian_gramSub M c)]
  push Not
  rfl

end LinearProgramming
