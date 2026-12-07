import SchubertSandwich.PolynomialSystems.Elimination.GramPolynomialRank
import Mathlib.Data.Rat.Cast.Order

/-! # Rational Gram ranks from characteristic coefficients -/

namespace PolynomialSystems

open Matrix Polynomial

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

private theorem squareRank_map {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (A : Matrix κ κ K) : (A.map f).rank = A.rank := by
  classical
  obtain ⟨V, U, e, hV, hU, hEq⟩ := Matrix.exists_rank_normal_form A
  let d : Fin A.rank ⊕ Fin (Fintype.card κ - A.rank) → K := Sum.elim (fun _ => 1) (fun _ => 0)
  have hDiag : V * A * U = (diagonal d).submatrix e e := by
    rw [hEq, ← Matrix.diagonal_one, ← Matrix.diagonal_zero, Matrix.fromBlocks_diagonal]
  let F : Matrix κ κ K →+* Matrix κ κ L := f.mapMatrix
  have hV' := (Matrix.isUnit_iff_isUnit_det (V.map f)).mp (hV.map F)
  have hU' := (Matrix.isUnit_iff_isUnit_det (U.map f)).mp (hU.map F)
  have hv := (Matrix.isUnit_iff_isUnit_det V).mp hV
  have hu := (Matrix.isUnit_iff_isUnit_det U).mp hU
  have hMapped : V.map f * A.map f * U.map f = (diagonal (f ∘ d)).submatrix e e := by
    have h := congrArg F hDiag
    simp only [F, map_mul, RingHom.mapMatrix_apply] at h
    rw [← Matrix.submatrix_map f e e (diagonal d), Matrix.diagonal_map f.map_zero] at h
    exact h
  have hRank : ((diagonal (f ∘ d)).submatrix e e).rank = ((diagonal d).submatrix e e).rank := by
    rw [Matrix.rank_submatrix, Matrix.rank_submatrix, Matrix.rank_diagonal, Matrix.rank_diagonal]
    exact Fintype.card_congr (Equiv.subtypeEquivRight (fun i => by
      exact map_ne_zero_iff f f.injective))
  calc
    _ = (V.map f * A.map f * U.map f).rank := by
      rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hU', Matrix.rank_mul_eq_right_of_isUnit_det
        _ _ hV']
    _ = ((diagonal (f ∘ d)).submatrix e e).rank := congrArg Matrix.rank hMapped
    _ = ((diagonal d).submatrix e e).rank := hRank
    _ = (V * A * U).rank := congrArg Matrix.rank hDiag.symm
    _ = A.rank := by rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hu,
      Matrix.rank_mul_eq_right_of_isUnit_det _ _ hv]

private theorem natTrailingDegree_map_field {K L : Type*} [Field K] [Field L]
    (f : K →+* L) (p : Polynomial K) : (p.map f).natTrailingDegree = p.natTrailingDegree := by
  by_cases h : p = 0
  · simp [h]
  have hm : p.map f ≠ 0 := Polynomial.map_ne_zero h
  apply le_antisymm
  · apply Polynomial.natTrailingDegree_le_of_ne_zero
    rw [Polynomial.coeff_map]
    exact (map_ne_zero_iff f f.injective).mpr (fun he => h (Polynomial.trailingCoeff_eq_zero.mp he))
  · apply Polynomial.natTrailingDegree_le_of_ne_zero
    intro he
    apply hm
    apply Polynomial.trailingCoeff_eq_zero.mp
    change (p.map f).coeff (p.map f).natTrailingDegree = 0
    rw [Polynomial.coeff_map, he, map_zero]

/-- Rational input Gram matrices have the same rank test as their real casts. -/
theorem rationalGram_trailingDegree (A : Matrix ι κ ℚ) :
    (A.transpose * A).charpoly.natTrailingDegree = Fintype.card κ - A.rank := by
  let f := Rat.castHom ℝ
  let G := A.transpose * A
  have hG : G.map f = (A.map f).transpose * A.map f := by
    change (A.transpose * A).map f = _
    rw [Matrix.map_mul, Matrix.transpose_map]
  have hRank : (A.map f).rank = A.rank := by
    rw [← Matrix.rank_transpose_mul_self (A.map f), ← hG, squareRank_map]
    exact Matrix.rank_transpose_mul_self A
  change G.charpoly.natTrailingDegree = _
  rw [← natTrailingDegree_map_field f G.charpoly, ← Matrix.charpoly_map, hG,
    gram_trailing_degree_real, hRank]

end PolynomialSystems
