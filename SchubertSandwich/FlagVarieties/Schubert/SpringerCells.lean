import SchubertSandwich.FlagVarieties.TypeA.Permutations.AdjacentSwapLength
import SchubertSandwich.FlagVarieties.Schubert.SpringerMultiplication
import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-! # The ascending product of upper Bruhat double cells

Unit diagonal factors identify the monomial presentation with the usual
upper--permutation--upper double cell. At an adjacent ascent its product
with the simple double cell is exactly the next double cell.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation
open scoped Classical Pointwise

variable {K : Type*} [Field K] {n : ℕ}

/-- Invertible diagonal weights viewed as an upper triangular frame. -/
def diagonalUpper (d : Fin n → Kˣ) : UpperUnits n K :=
  ⟨Matrix.GeneralLinearGroup.mk'' (Matrix.diagonal (fun j => (d j : K))) (by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun j => (d j).isUnit), by
      intro i j hji
      exact Matrix.diagonal_apply_ne _ hji.ne'⟩

/-- An upper triangular right factor preserves a Bruhat double cell. -/
theorem borelDoubleCell_mul_upper {w : Equiv.Perm (Fin n)}
    {M : Matrix (Fin n) (Fin n) K} (hM : M ∈ borelDoubleCell w) (b : UpperUnits n K) :
    M * b.val.val ∈ borelDoubleCell w := by
  obtain ⟨L, R, d, rfl⟩ := hM
  refine ⟨L, ⟨R.val * b.val, R.prop.mul b.prop⟩, d, ?_⟩
  exact Matrix.mul_assoc _ _ _

/-- A monomial simple frame is a signed simple representative followed by diagonal weights. -/
theorem monomial_simple_eq_signed (a : AdjacentPosition n) (d : Fin n → Kˣ) :
    monomialMatrix (adjacentTransposition a) d =
      simpleBruhatMatrix a 0 *
        (diagonalUpper (fun j => (signedSwapWeights a j)⁻¹ * d j)).val.val := by
  rw [← monomialMatrix_signedSwap]
  change _ = monomialMatrix (adjacentTransposition a) (signedSwapWeights a) *
    Matrix.diagonal (fun j => (((signedSwapWeights a j)⁻¹ * d j : Kˣ) : K))
  rw [← monomialMatrix_refl, monomialMatrix_mul_monomial]
  simp only [Equiv.refl_trans]
  congr 1
  funext j
  simp only [Equiv.refl_apply, mul_inv_cancel_left]

/-- The monomial presentation of a double cell equals the ordinary upper--permutation--upper one. -/
theorem mem_borelDoubleCell_iff (w : Equiv.Perm (Fin n))
    (M : Matrix (Fin n) (Fin n) K) :
    M ∈ borelDoubleCell w ↔ ∃ b c : UpperUnits n K,
      M = b.val.val * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K) * c.val.val := by
  constructor
  · rintro ⟨b, c, d, hM⟩
    refine ⟨b, ⟨(diagonalUpper d).val * c.val, (diagonalUpper d).prop.mul c.prop⟩, ?_⟩
    rw [hM, monomialMatrix_eq_perm_diagonal]
    change b.val.val * ((w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K) *
        Matrix.diagonal (fun j => (d j : K))) * c.val.val =
      b.val.val * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) K) *
        (Matrix.diagonal (fun j => (d j : K)) * c.val.val)
    simp only [Matrix.mul_assoc]
  · rintro ⟨b, c, hM⟩
    refine ⟨b, c, fun _ => 1, ?_⟩
    simpa only [monomialMatrix_eq_perm_diagonal, Units.val_one, Matrix.diagonal_one,
      Matrix.mul_one] using hM

/-- Springer's ascending adjacent double-cell multiplication rule for general linear matrices. -/
theorem springer_mul_ascent (w : Equiv.Perm (Fin n)) (a : AdjacentPosition n)
    (ha : w a.left < w a.right) :
    (borelDoubleCell (K := K) w) * borelDoubleCell (adjacentTransposition a) =
      borelDoubleCell (rightAdjacentSwap w a) := by
  apply Set.Subset.antisymm
  · rintro M ⟨X, ⟨b, c, d, rfl⟩, Y, ⟨e, f, k, rfl⟩, rfl⟩
    let middle : UpperUnits n K := ⟨c.val * e.val, c.prop.mul e.prop⟩
    have hbase : b.val.val * monomialMatrix w d * middle.val.val ∈ borelDoubleCell w :=
      ⟨b, middle, d, rfl⟩
    have hsimple := borelDoubleCell_mul_simple hbase a ha (0 : K)
    have hright := borelDoubleCell_mul_upper
      (borelDoubleCell_mul_upper hsimple
        (diagonalUpper (fun j => (signedSwapWeights a j)⁻¹ * k j))) f
    rw [monomial_simple_eq_signed a k]
    simpa only [middle, Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_assoc] using hright
  · rintro M ⟨b, c, d, rfl⟩
    let oneB : UpperUnits n K := ⟨1, Matrix.blockTriangular_one⟩
    let X := b.val.val * monomialMatrix w (fun _ => (1 : Kˣ))
    let Y := monomialMatrix (adjacentTransposition a) d * c.val.val
    refine ⟨X, ⟨b, oneB, fun _ => 1, (Matrix.mul_one _).symm⟩,
      Y, ⟨oneB, c, d, by simp only [Y, oneB, Units.val_one, Matrix.one_mul]⟩, ?_⟩
    change (b.val.val * monomialMatrix w (fun _ => (1 : Kˣ))) *
      (monomialMatrix (adjacentTransposition a) d * c.val.val) = _
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (monomialMatrix w _),
      monomialMatrix_mul_monomial]
    simp only [one_mul]
    change b.val.val * (monomialMatrix (rightAdjacentSwap w a) d * c.val.val) =
      b.val.val * monomialMatrix (rightAdjacentSwap w a) d * c.val.val
    exact (Matrix.mul_assoc _ _ _).symm

/-- The adjacent length-additive form of the general linear Bruhat multiplication rule. -/
theorem springer_mul_length (w : Equiv.Perm (Fin n)) (a : AdjacentPosition n)
    (ha : length (rightAdjacentSwap w a) = length w + 1) :
    (borelDoubleCell (K := K) w) * borelDoubleCell (adjacentTransposition a) =
      borelDoubleCell (rightAdjacentSwap w a) := by
  apply springer_mul_ascent w a
  rcases descent_or_ascent w a with hd | hlt
  · have hdrop := length_rightAdjacentSwap_of_descent w a hd
    omega
  · exact hlt

end SchubertIntersections
