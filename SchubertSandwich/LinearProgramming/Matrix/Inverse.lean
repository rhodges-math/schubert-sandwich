import SchubertSandwich.LinearProgramming.Matrix.Gram
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # Gram and bordered-minor formulas for matrix inversion

For an integer matrix `B`, the Gram matrix `BᵀB` has positive leading minors
when `B` is invertible. Bordering it with coordinate vectors computes inverse
entries using the same fraction-free elimination as integer LP.
-/

namespace LinearProgramming

open Matrix

/-- The column Gram matrix of the active square integer matrix. -/
def inverseGram (B : ℕ → ℕ → ℤ) (d : ℕ) : ℕ → ℕ → ℤ :=
  gram (fun i j => B j i) d

/-- The Gram matrix bordered by column `e_j`, row `e_iᵀ`, and a zero corner. -/
def inverseBorder (B : ℕ → ℕ → ℤ) (d i j : ℕ) (a b : ℕ) : ℤ :=
  if a < d then
    if b < d then inverseGram B d a b else if a = j then 1 else 0
  else if b < d then if b = i then 1 else 0 else 0

/-- The common positive denominator used for every inverse entry. -/
def inverseDen (B : ℕ → ℕ → ℤ) (d : ℕ) : ℤ := leadMinor (inverseGram B d) d

/-- The signed bordered determinant giving one numerator of the Gram inverse. -/
def inverseCofactor (B : ℕ → ℕ → ℤ) (d i j : ℕ) : ℤ :=
  -borderedMinor (inverseBorder B d i j) d d d

/-- The numerator of the inverse of `B / D`, with common denominator `inverseDen B d`. -/
def inverseNum (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (i j : ℕ) : ℤ :=
  D * ∑ k : Fin d, inverseCofactor B d i k * B j k

/-- The absolute row sum of the common-denominator inverse numerator matrix. -/
def inverseRowSum (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (i : ℕ) : ℤ :=
  ∑ j : Fin d, |inverseNum B d D i j|

/-- The inverse numerator matrix applied to an integer vector. -/
def inverseMulVecNum (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (X : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j : Fin d, inverseNum B d D i j * X j

/-- The active Gram matrix is the transpose-product of the active matrix. -/
theorem inverseGram_matrix_eq (B : ℕ → ℕ → ℤ) (d : ℕ) :
    (Matrix.of fun i j : Fin d => inverseGram B d i j) =
      (Matrix.of fun i j : Fin d => B i j)ᵀ * (Matrix.of fun i j : Fin d => B i j) := by
  ext i j
  simp only [of_apply, inverseGram, gram, mul_apply, transpose_apply]

/-- The common denominator is the square of the original integer determinant. -/
theorem inverseDen_eq_det_sq (B : ℕ → ℕ → ℤ) (d : ℕ) :
    inverseDen B d = (Matrix.of fun i j : Fin d => B i j).det ^ 2 := by
  rw [inverseDen, leadMinor, inverseGram_matrix_eq, det_mul, det_transpose, pow_two]

/-- The denominator is positive exactly when the active matrix is nonsingular. -/
theorem inverseDen_pos_iff (B : ℕ → ℕ → ℤ) (d : ℕ) :
    0 < inverseDen B d ↔ (Matrix.of fun i j : Fin d => B i j).det ≠ 0 := by
  rw [inverseDen_eq_det_sq, sq_pos_iff]

/-- The leading Gram block of every border agrees with the original Gram block. -/
theorem inverseBorder_leadMinor (B : ℕ → ℕ → ℤ) (d i j l : ℕ) (hl : l ≤ d) :
    leadMinor (inverseBorder B d i j) l = leadMinor (inverseGram B d) l := by
  unfold leadMinor
  congr 1
  ext a b
  simp only [of_apply, inverseBorder, ite_eq_left (a.isLt.trans_le hl),
    ite_eq_left (b.isLt.trans_le hl)]

/-- Every leading Gram minor is positive when the original integer matrix is invertible. -/
theorem inverseGram_leadMinor_pos (B : ℕ → ℕ → ℤ) (d : ℕ)
    (hB : (Matrix.of fun i j : Fin d => B i j).det ≠ 0) {l : ℕ} (hl : l ≤ d) :
    0 < leadMinor (inverseGram B d) l := by
  let Q : Matrix (Fin d) (Fin d) ℚ := fun i j => (B i j : ℚ)
  have hQ : Q.det ≠ 0 := by
    have hc := det_intCast (Matrix.of fun i j : Fin d => B i j)
    change ((Matrix.of fun i j : Fin d => B i j).det : ℚ) = Q.det at hc
    rw [← hc]
    exact Int.cast_ne_zero.mpr hB
  let := Q.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hQ)
  have hinj : Function.Injective Q.mulVec := mulVec_injective_of_invertible Q
  have hrows : RowsIndep (fun i j => B j i) d d := by
    intro x hx
    apply hinj
    ext i
    have hi := hx i
    simpa only [Q, mulVec, dotProduct, mul_comm, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero] using hi
  exact gram_leadMinor_pos hrows hl

/-- All leading prefixes tested by border elimination are nonzero for an invertible input. -/
theorem inverseBorder_leadMinor_pos (B : ℕ → ℕ → ℤ) (d i j : ℕ)
    (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0) {l : ℕ} (hl : l ≤ d) :
    0 < leadMinor (inverseBorder B d i j) l := by
  rw [inverseBorder_leadMinor B d i j l hl]
  exact inverseGram_leadMinor_pos B d hB hl

/-- All positive leading Gram minors are nonzero exactly for nonsingular active input. -/
theorem inverseGram_prefixes_iff (B : ℕ → ℕ → ℤ) (d : ℕ) :
    (∀ l, l ≤ d → 0 < leadMinor (inverseGram B d) l) ↔
      (Matrix.of fun a b : Fin d => B a b).det ≠ 0 := by
  constructor
  · intro h
    exact (inverseDen_pos_iff B d).mp (h d le_rfl)
  · intro h l hl
    exact inverseGram_leadMinor_pos B d h hl

/-- The active border is the corresponding two-by-two block matrix. -/
theorem inverseBorder_matrix_eq (B : ℕ → ℕ → ℤ) (d : ℕ) (i j : Fin d) :
    (Matrix.of fun a b : Fin (d + 1) => inverseBorder B d i j a b).submatrix
        finSumFinEquiv finSumFinEquiv =
      fromBlocks (Matrix.of fun a b : Fin d => inverseGram B d a b)
        (Matrix.of fun a (_ : Fin 1) => if a = j then 1 else 0)
        (Matrix.of fun (_ : Fin 1) b => if b = i then 1 else 0) 0 := by
  ext a b
  cases a with
  | inl a =>
    cases b with
    | inl b => simp [inverseBorder, a.isLt, b.isLt]
    | inr b =>
      have hb : b = 0 := Subsingleton.elim _ _
      subst b
      simp [inverseBorder, a.isLt, Fin.ext_iff]
  | inr a =>
    have ha : a = 0 := Subsingleton.elim _ _
    subst a
    cases b with
    | inl b => simp [inverseBorder, b.isLt, Fin.ext_iff]
    | inr b =>
      have hb : b = 0 := Subsingleton.elim _ _
      subst b
      simp [inverseBorder]

/-- A coordinate border of an invertible rational matrix records a signed inverse entry. -/
theorem det_coordinate_border {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℚ) (hG : G.det ≠ 0) (i j : ι) :
    (fromBlocks G (Matrix.of fun a (_ : Fin 1) => if a = j then 1 else 0)
      (Matrix.of fun (_ : Fin 1) b => if b = i then 1 else 0) 0).det =
      -G.det * G⁻¹ i j := by
  let := G.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hG)
  rw [det_fromBlocks₁₁, invOf_eq_nonsing_inv]
  simp [det_unique, Matrix.mul_apply]

/-- The signed integer border gives the inverse Gram entry with a common positive denominator. -/
theorem inverseCofactor_eq (B : ℕ → ℕ → ℤ) (d : ℕ)
    (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0) (i j : Fin d) :
    (inverseCofactor B d i j : ℚ) = (inverseDen B d : ℚ) *
      (Matrix.of fun a b : Fin d => (inverseGram B d a b : ℚ))⁻¹ i j := by
  let G : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun a b => (inverseGram B d a b : ℚ)
  have hden : (inverseDen B d : ℚ) = G.det :=
    det_intCast (Matrix.of fun a b : Fin d => inverseGram B d a b)
  have hG : G.det ≠ 0 := by
    rw [← hden]
    exact Int.cast_ne_zero.mpr (ne_of_gt ((inverseDen_pos_iff B d).mpr hB))
  have hdet : ((borderedMinor (inverseBorder B d i j) d d d : ℤ) : ℚ) =
      (fromBlocks G (Matrix.of fun a (_ : Fin 1) => if a = j then 1 else 0)
        (Matrix.of fun (_ : Fin 1) b => if b = i then 1 else 0) 0).det := by
    rw [borderedMinor_self, leadMinor, det_intCast]
    calc
      _ = (((Matrix.of fun a b : Fin (d + 1) => inverseBorder B d i j a b).submatrix
          finSumFinEquiv finSumFinEquiv).map (Int.cast : ℤ → ℚ)).det :=
        (det_submatrix_equiv_self finSumFinEquiv _).symm
      _ = _ := by
        rw [inverseBorder_matrix_eq]
        congr 1
        ext a b
        cases a <;> cases b <;> simp only [G, fromBlocks_apply₁₁,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, map_apply,
          of_apply, Matrix.zero_apply, apply_ite, Int.cast_one, Int.cast_zero]
        all_goals split_ifs <;> rfl
  change (inverseCofactor B d i j : ℚ) = (inverseDen B d : ℚ) * G⁻¹ i j
  rw [inverseCofactor, Int.cast_neg, hdet, det_coordinate_border G hG i j, ← hden]
  ring

/-- The Gram inverse multiplied by the original transpose is the original inverse. -/
theorem inverse_gram_mul_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℚ) (hB : B.det ≠ 0) : (Bᵀ * B)⁻¹ * Bᵀ = B⁻¹ := by
  apply (inv_eq_left_inv ?_).symm
  rw [Matrix.mul_assoc]
  exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (by
    rw [det_mul, det_transpose]
    exact mul_ne_zero hB hB))

/-- The chosen integer numerator equals the common denominator times the scaled inverse entry. -/
theorem inverseNum_eq (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ)
    (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0) (i j : Fin d) :
    (inverseNum B d D i j : ℚ) = (inverseDen B d : ℚ) * (D : ℚ) *
      (Matrix.of fun a b : Fin d => (B a b : ℚ))⁻¹ i j := by
  let Q : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun a b => (B a b : ℚ)
  let G : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun a b => (inverseGram B d a b : ℚ)
  have hQ : Q.det ≠ 0 := by
    have hc := det_intCast (Matrix.of fun a b : Fin d => B a b)
    change ((Matrix.of fun a b : Fin d => B a b).det : ℚ) = Q.det at hc
    rw [← hc]
    exact Int.cast_ne_zero.mpr hB
  have hG : G = Qᵀ * Q := by
    ext a b
    simp [G, Q, inverseGram, gram, Matrix.mul_apply]
  have hinverse : G⁻¹ * Qᵀ = Q⁻¹ := by
    rw [hG]
    exact inverse_gram_mul_transpose Q hQ
  have hentry := congrArg (fun M : Matrix (Fin d) (Fin d) ℚ => M i j) hinverse
  change (inverseNum B d D i j : ℚ) = (inverseDen B d : ℚ) * (D : ℚ) * Q⁻¹ i j
  rw [inverseNum, Int.cast_mul, Int.cast_sum]
  simp_rw [Int.cast_mul, inverseCofactor_eq B d hB]
  change (D : ℚ) * (∑ k, (inverseDen B d : ℚ) * G⁻¹ i k * Q j k) =
    (inverseDen B d : ℚ) * (D : ℚ) * Q⁻¹ i j
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← hentry]
  simp only [Matrix.mul_apply, transpose_apply]
  ring

/-- Every scaled inverse entry has the same positive integer denominator. -/
theorem inverseNum_div_den (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ)
    (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0) (i j : Fin d) :
    (inverseNum B d D i j : ℚ) / inverseDen B d = (D : ℚ) *
      (Matrix.of fun a b : Fin d => (B a b : ℚ))⁻¹ i j := by
  have hden : (inverseDen B d : ℚ) ≠ 0 :=
    Int.cast_ne_zero.mpr (ne_of_gt ((inverseDen_pos_iff B d).mpr hB))
  rw [div_eq_iff hden, inverseNum_eq B d D hB i j]
  ring

/-- The inverse of the rational matrix `B/D` is exactly the common-denominator output. -/
theorem inverse_div_eq (B : ℕ → ℕ → ℤ) (d : ℕ) (D : ℤ) (hD : D ≠ 0)
    (hB : (Matrix.of fun a b : Fin d => B a b).det ≠ 0) :
    (Matrix.of fun a b : Fin d => (B a b : ℚ) / (D : ℚ))⁻¹ =
      Matrix.of fun a b : Fin d => (inverseNum B d D a b : ℚ) / inverseDen B d := by
  let Q : Matrix (Fin d) (Fin d) ℚ := Matrix.of fun a b => (B a b : ℚ)
  have hD' : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD
  have hQ : Q.det ≠ 0 := by
    have hc := det_intCast (Matrix.of fun a b : Fin d => B a b)
    change ((Matrix.of fun a b : Fin d => B a b).det : ℚ) = Q.det at hc
    rw [← hc]
    exact Int.cast_ne_zero.mpr hB
  have hscale : (Matrix.of fun a b : Fin d => (B a b : ℚ) / (D : ℚ)) =
      (D : ℚ)⁻¹ • Q := by
    ext a b
    simp [Q, div_eq_mul_inv, mul_comm]
  have hinv : (Matrix.of fun a b : Fin d => (B a b : ℚ) / (D : ℚ))⁻¹ =
      (D : ℚ) • Q⁻¹ := by
    apply inv_eq_right_inv
    rw [hscale, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr hQ), inv_mul_cancel₀ hD', one_smul]
  rw [hinv]
  ext a b
  exact (inverseNum_div_den B d D hB a b).symm

end LinearProgramming
