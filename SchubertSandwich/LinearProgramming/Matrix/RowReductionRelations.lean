import SchubertSandwich.LinearProgramming.Matrix.RowReduction
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Gram-border formulas for first-free relations

An invertible Gram prefix determines the coefficients before the first free coordinate.
The singular next Gram block forces that relation to vanish in the original row space.
-/

open Matrix
open scoped BigOperators

namespace LinearProgramming

/-- The bordered natural-entry matrix is the corresponding finite block matrix. -/
theorem rowRelationBorder_matrix_eq {R : Type*} [CommRing R]
    (B : ℕ → ℕ → R) (d k : ℕ) (i : Fin k) :
    (Matrix.of fun a b : Fin (k + 1) => rowRelationBorder B d k i a b).submatrix
        finSumFinEquiv finSumFinEquiv =
      fromBlocks (Matrix.of fun a b : Fin k => gram B d a b)
        (Matrix.of fun a (_ : Fin 1) => gram B d a k)
        (Matrix.of fun (_ : Fin 1) b => if b = i then 1 else 0) 0 := by
  ext a b
  rcases a with a | a
  · rcases b with b | b
    · simp [rowRelationBorder, a.isLt, b.isLt]
    · have hb : b = 0 := Subsingleton.elim _ _
      subst b
      simp [rowRelationBorder, a.isLt]
  · have ha : a = 0 := Subsingleton.elim _ _
    subst a
    rcases b with b | b
    · simp [rowRelationBorder, b.isLt, Fin.ext_iff]
    · have hb : b = 0 := Subsingleton.elim _ _
      subst b
      simp [rowRelationBorder]

/-- A Gram border with one coordinate row gives the corresponding inverse action. -/
theorem det_row_relation_border {k : ℕ} (G : Matrix (Fin k) (Fin k) ℚ)
    (r : Fin k → ℚ) (hG : G.det ≠ 0) (i : Fin k) :
    (fromBlocks G (Matrix.of fun a (_ : Fin 1) => r a)
      (Matrix.of fun (_ : Fin 1) b => if b = i then 1 else 0) 0).det =
      -G.det * (G⁻¹ *ᵥ r) i := by
  classical
  obtain ⟨hInv⟩ := (G.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hG)).nonempty_invertible
  let := hInv
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
  simp [Matrix.det_unique, Matrix.mul_apply, Matrix.mulVec, dotProduct, ite_mul]

/-- A bordered numerator is the Gram determinant times the negative inverse action. -/
theorem rowRelationNumerator_eq_inverse_action (B : ℕ → ℕ → ℚ) (d k : ℕ)
    (hG : leadMinor (gram B d) k ≠ 0) (i : Fin k) :
    rowRelationNumerator B d k i = -leadMinor (gram B d) k *
      ((Matrix.of fun a b : Fin k => gram B d a b)⁻¹ *ᵥ
        (fun a : Fin k => gram B d a k)) i := by
  have hblock := congrArg Matrix.det (rowRelationBorder_matrix_eq B d k i)
  rw [Matrix.det_submatrix_equiv_self] at hblock
  calc
    rowRelationNumerator B d k i = leadMinor (rowRelationBorder B d k i) (k + 1) := by
      simp only [rowRelationNumerator, ite_eq_left i.isLt]
    _ = _ := hblock
    _ = _ := det_row_relation_border _ _ hG i

/-- The next Gram prefix splits into the invertible prefix and its last row and column. -/
theorem gram_succ_matrix_eq {R : Type*} [CommRing R] (B : ℕ → ℕ → R) (d k : ℕ) :
    (Matrix.of fun a b : Fin (k + 1) => gram B d a b).submatrix
        finSumFinEquiv finSumFinEquiv =
      fromBlocks (Matrix.of fun a b : Fin k => gram B d a b)
        (Matrix.of fun a (_ : Fin 1) => gram B d a k)
        (Matrix.of fun (_ : Fin 1) b => gram B d k b)
        (Matrix.of fun (_ _ : Fin 1) => gram B d k k) := by
  ext a b
  rcases a with a | a
  · rcases b with b | b
    · simp
    · have hb : b = 0 := Subsingleton.elim _ _
      subst b
      simp
  · have ha : a = 0 := Subsingleton.elim _ _
    subst a
    rcases b with b | b
    · simp
    · have hb : b = 0 := Subsingleton.elim _ _
      subst b
      simp

/-- Singularity of the next Gram prefix forces its last scalar Schur complement to vanish. -/
theorem gram_last_schur_eq_zero (B : ℕ → ℕ → ℚ) (d k : ℕ)
    (hG : leadMinor (gram B d) k ≠ 0) (hnext : leadMinor (gram B d) (k + 1) = 0) :
    gram B d k k - (fun a : Fin k => gram B d k a) ⬝ᵥ
      ((Matrix.of fun a b : Fin k => gram B d a b)⁻¹ *ᵥ
        (fun a : Fin k => gram B d a k)) = 0 := by
  let G := Matrix.of fun a b : Fin k => gram B d a b
  have hG' : G.det ≠ 0 := hG
  obtain ⟨hInv⟩ := (G.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hG')).nonempty_invertible
  let := hInv
  have hblock := congrArg Matrix.det (gram_succ_matrix_eq B d k)
  rw [Matrix.det_submatrix_equiv_self] at hblock
  have hzero : (fromBlocks G (Matrix.of fun a (_ : Fin 1) => gram B d a k)
      (Matrix.of fun (_ : Fin 1) b => gram B d k b)
      (Matrix.of fun (_ _ : Fin 1) => gram B d k k)).det = 0 :=
    hblock.symm.trans hnext
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, Matrix.mul_assoc] at hzero
  have hlast := (mul_eq_zero.mp hzero).resolve_left hG'
  simpa only [Matrix.det_unique, Matrix.sub_apply, Matrix.of_apply,
    Matrix.mul_apply, Matrix.mulVec, dotProduct] using hlast

/-- Vanishing of the row Gram action forces the underlying row combination to vanish. -/
theorem vecMul_eq_zero_of_vecMul_gram_eq_zero {m n : ℕ}
    (B : Matrix (Fin m) (Fin n) ℚ) (v : Fin m → ℚ)
    (hv : v ᵥ* (B * Bᵀ) = 0) : v ᵥ* B = 0 := by
  have hscalar : (v ᵥ* B) ⬝ᵥ (v ᵥ* B) = 0 := by
    calc
      (v ᵥ* B) ⬝ᵥ (v ᵥ* B) = v ⬝ᵥ ((B * Bᵀ) *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = (v ᵥ* (B * Bᵀ)) ⬝ᵥ v := Matrix.dotProduct_mulVec _ _ _
      _ = 0 := by rw [hv, zero_dotProduct]
  have hcoords := (Finset.sum_mul_self_eq_zero_iff Finset.univ (v ᵥ* B)).mp hscalar
  ext i
  exact hcoords i (Finset.mem_univ _)

/-- The first-free Gram-border relation annihilates the first dependent row prefix. -/
theorem rowRelation_prefix_vecMul_eq_zero (B : ℕ → ℕ → ℚ) (d k : ℕ)
    (hG : leadMinor (gram B d) k ≠ 0) (hnext : leadMinor (gram B d) (k + 1) = 0) :
    (fun i : Fin (k + 1) => rowRelationNumerator B d k i / leadMinor (gram B d) k) ᵥ*
      (Matrix.of fun i : Fin (k + 1) => fun j : Fin d => B i j) = 0 := by
  let G := Matrix.of fun a b : Fin k => gram B d a b
  let r : Fin k → ℚ := fun a => gram B d a k
  let c := G⁻¹ *ᵥ r
  let H := Matrix.of fun a b : Fin (k + 1) => gram B d a b
  let P := Matrix.of fun a : Fin (k + 1) => fun j : Fin d => B a j
  let v : Fin (k + 1) → ℚ := fun i =>
    rowRelationNumerator B d k i / leadMinor (gram B d) k
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  have hG' : G.det ≠ 0 := hG
  have hc : G *ᵥ c = r := by
    dsimp only [c]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG'),
      Matrix.one_mulVec]
  have hv : v ∘ e = Sum.elim (-c) (fun _ : Fin 1 => 1) := by
    funext a
    rcases a with a | a
    · change rowRelationNumerator B d k a / leadMinor (gram B d) k = -c a
      rw [rowRelationNumerator_eq_inverse_action B d k hG a]
      dsimp only [c, G, r]
      field_simp
    · have ha : a = 0 := Subsingleton.elim _ _
      subst a
      change rowRelationNumerator B d k k / leadMinor (gram B d) k = 1
      rw [rowRelationNumerator_self, div_self hG]
  have hblock : H.submatrix e e *ᵥ (v ∘ e) = 0 := by
    rw [show H.submatrix e e = _ from gram_succ_matrix_eq B d k, hv,
      Matrix.fromBlocks_mulVec]
    funext a
    rcases a with a | a
    · change (G *ᵥ (-c) +
        (Matrix.of fun (a : Fin k) (_ : Fin 1) => gram B d a k) *ᵥ
          (fun _ : Fin 1 => 1)) a = 0
      rw [Matrix.mulVec_neg, hc]
      simp [Matrix.mulVec, dotProduct, r]
    · have ha : a = 0 := Subsingleton.elim _ _
      subst a
      change ((Matrix.of fun (_ : Fin 1) (b : Fin k) => gram B d k b) *ᵥ (-c) +
        (Matrix.of fun (_ _ : Fin 1) => gram B d k k) *ᵥ (fun _ : Fin 1 => 1)) 0 = 0
      rw [Matrix.mulVec_neg]
      have hlast := gram_last_schur_eq_zero B d k hG hnext
      change gram B d k k - (fun a : Fin k => gram B d k a) ⬝ᵥ c = 0 at hlast
      simpa [Matrix.mulVec, dotProduct, sub_eq_add_neg, add_comm] using hlast
  have hH : H *ᵥ v = 0 := by
    rw [Matrix.submatrix_mulVec_equiv] at hblock
    have hcomp : (v ∘ e) ∘ e.symm = v := by funext i; simp
    rw [hcomp] at hblock
    ext i
    simpa only [Function.comp_apply, e.apply_symm_apply, Pi.zero_apply] using
      congrFun hblock (e.symm i)
  have hsym : Hᵀ = H := by
    ext i j
    simp only [H, Matrix.transpose_apply, Matrix.of_apply, gram, mul_comm]
  have hHrow : v ᵥ* H = 0 := by rw [← Matrix.mulVec_transpose, hsym]; exact hH
  have hGram : H = P * Pᵀ := by ext i j; rfl
  rw [hGram] at hHrow
  exact vecMul_eq_zero_of_vecMul_gram_eq_zero P v hHrow

/-- Extending the first-free relation by zero preserves its row-kernel equation. -/
theorem rowRelation_vecMul_eq_zero (B : ℕ → ℕ → ℚ) (d k : ℕ) (hk : k + 1 ≤ d)
    (hG : leadMinor (gram B d) k ≠ 0) (hnext : leadMinor (gram B d) (k + 1) = 0) :
    (fun i : Fin d => rowRelationNumerator B d k i / leadMinor (gram B d) k) ᵥ*
      (Matrix.of fun i j : Fin d => B i j) = 0 := by
  ext j
  change (∑ i : Fin d, rowRelationNumerator B d k i / leadMinor (gram B d) k * B i j) = 0
  rw [Fin.sum_univ_eq_sum_range
    (fun i => rowRelationNumerator B d k i / leadMinor (gram B d) k * B i j) d]
  have hsum := Finset.sum_subset (Finset.range_mono hk)
    (f := fun i => rowRelationNumerator B d k i / leadMinor (gram B d) k * B i j)
    (fun i _ hi => by
      have hki : k < i := by simp only [Finset.mem_range] at hi; omega
      rw [rowRelationNumerator_eq_zero_of_lt hki, zero_div, zero_mul])
  rw [← hsum]
  have hp := congrFun (rowRelation_prefix_vecMul_eq_zero B d k hG hnext) j
  change (∑ i : Fin (k + 1),
    rowRelationNumerator B d k i / leadMinor (gram B d) k * B i j) = 0 at hp
  rw [Fin.sum_univ_eq_sum_range
    (fun i => rowRelationNumerator B d k i / leadMinor (gram B d) k * B i j) (k + 1)] at hp
  exact hp

/-- The deterministic first-free vector lies in the left kernel of a singular matrix. -/
theorem firstFreeVector_vecMul_eq_zero {B : ℕ → ℕ → ℚ} {d : ℕ} (hd : 0 < d)
    (hdet : (Matrix.of fun i j : Fin d => B i j).det = 0) :
    firstFreeVector B d ᵥ* (Matrix.of fun i j : Fin d => B i j) = 0 := by
  have hm := firstDependentRow_mem (dependentRowPrefixes_nonempty hd hdet)
  have hfree := mem_dependentRowPrefixes.mp hm
  exact rowRelation_vecMul_eq_zero B d (firstDependentRow B d) (by omega)
    (firstDependentRow_prefix_ne_zero B d le_rfl) hfree.2

end LinearProgramming
