import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.RationalGramRank
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Toeplitz
import SchubertSandwich.PolynomialSystems.Elimination.UnivariateMagnitude

/-! # Rank of an integer matrix from its Gram coefficients -/

namespace PolynomialSystems

open Matrix Polynomial

variable {m n : ℕ}

/-- Read a rational rank as the degree of the reversed Gram characteristic polynomial. -/
theorem integerGram_reversedDegree (A : Matrix (Fin m) (Fin n) ℤ) :
    (A.transpose * A).charpolyRev.natDegree = (A.map (Int.castRingHom ℚ)).rank := by
  let f := Int.castRingHom ℚ
  let G := A.transpose * A
  have hMap : (G.map f).charpoly = G.charpoly.map f := Matrix.charpoly_map G f
  have hMul : G.map f = (A.map f).transpose * A.map f := by
    rw [show G = A.transpose * A from rfl, Matrix.map_mul, Matrix.transpose_map]
  have hD : G.charpoly.natDegree = n := by simp
  have hTail : G.charpoly.natTrailingDegree = n - (A.map f).rank := by
    have hNZ : G.charpoly ≠ 0 := G.charpoly_monic.ne_zero
    have hG : G.charpoly.natTrailingDegree = (G.charpoly.map f).natTrailingDegree := by
      apply le_antisymm
      · apply Polynomial.natTrailingDegree_le_of_ne_zero
        intro h
        apply (Polynomial.map_ne_zero_iff (f := f) Int.cast_injective).mpr hNZ
        apply Polynomial.trailingCoeff_eq_zero.mp
        change (G.charpoly.map f).coeff (G.charpoly.map f).natTrailingDegree = 0
        rw [Polynomial.coeff_map, h, map_zero]
      · apply Polynomial.natTrailingDegree_le_of_ne_zero
        rw [Polynomial.coeff_map]
        exact (map_ne_zero_iff f Int.cast_injective).mpr
          (fun h => hNZ (Polynomial.trailingCoeff_eq_zero.mp h))
    rw [hG, ← hMap, hMul, rationalGram_trailingDegree, Fintype.card_fin]
  change G.charpolyRev.natDegree = (A.map f).rank
  rw [← Matrix.reverse_charpoly, reverse_natDegree, hD, hTail,
    Nat.sub_sub_self (Matrix.rank_le_width _)]

/-- All characteristic coefficients fit the product of the dimension and
the common entry magnitude in the exponent. -/
theorem charpoly_coeff_natAbs_le (M : Matrix (Fin n) (Fin n) ℤ) (W : ℕ)
    (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ W) (k : ℕ) :
    (M.charpoly.coeff k).natAbs ≤ 2 ^ ((n + W + 1) * n) := by
  let D := intMagnitudeMeasure
  let E := D.polyCoefficients
  have hE (i j : Fin n) : E.weight (M.charmatrix i j) ≤ 2 ^ (W + 1) := by
    apply (E.weight_sub_le _ _).trans
    have hDiag : E.weight (diagonal (fun _ : Fin n => (X : Polynomial ℤ)) i j) ≤ 1 := by
      rw [Matrix.diagonal_apply]
      split
      · exact D.polyWeight_X.le
      · exact E.weight_zero.le.trans (by decide)
    have hConst : E.weight (C (M i j)) ≤ 2 ^ W := (D.polyWeight_C _).trans_le (hM i j)
    calc
      E.weight _ + E.weight _ ≤ 1 + 2 ^ W := Nat.add_le_add hDiag hConst
      _ ≤ 2 ^ (W + 1) := by have h := Nat.two_pow_pos W; rw [pow_succ, Nat.mul_two]; omega
  have hDet := E.weight_det_le M.charmatrix (2 ^ (W + 1)) hE
  rw [Fintype.card_fin] at hDet
  apply (D.polyWeight_coeff_le M.charpoly k).trans (hDet.trans ?_)
  have hFact : n.factorial ≤ (2 ^ n) ^ n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  rw [show (n + W + 1) * n = n * n + (W + 1) * n by
    rw [← Nat.add_mul, Nat.add_assoc], pow_add (2 : ℕ) (n * n) ((W + 1) * n),
    pow_mul (2 : ℕ) n n, pow_mul (2 : ℕ) (W + 1) n]
  exact Nat.mul_le_mul_right _ hFact

end PolynomialSystems
