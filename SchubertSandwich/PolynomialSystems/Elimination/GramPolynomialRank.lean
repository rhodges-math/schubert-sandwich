import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Div

/-! # Matrix rank computed by the lowest characteristic coefficient of a Gram matrix -/

namespace PolynomialSystems

open Matrix Polynomial

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- A real Gram characteristic polynomial has trailing degree equal to the nullity. -/
theorem gram_trailing_degree_real (A : Matrix ι κ ℝ) :
    (A.transpose * A).charpoly.natTrailingDegree = Fintype.card κ - A.rank := by
  classical
  let G := A.transpose * A
  have hG : G.IsHermitian := by
    have h := Matrix.isHermitian_conjTranspose_mul_self A
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hRank : A.rank = Fintype.card {i // hG.eigenvalues i ≠ 0} := by
    rw [← Matrix.rank_transpose_mul_self A]
    exact hG.rank_eq_card_non_zero_eigs
  change G.charpoly.natTrailingDegree = _
  rw [← Polynomial.rootMultiplicity_eq_natTrailingDegree', ← Polynomial.count_roots,
    hG.roots_charpoly_eq_eigenvalues, Multiset.count_eq_card_filter_eq, Multiset.filter_map,
    Multiset.card_map]
  change (Finset.univ.val.filter (fun i => (0 : ℝ) = hG.eigenvalues i)).card = _
  rw [← Finset.filter_val]
  let S := Finset.univ.filter (fun i : κ => (0 : ℝ) = hG.eigenvalues i)
  change S.card = _
  rw [hRank, ← Fintype.card_coe]
  have e : S ≃ {i : κ // ¬hG.eigenvalues i ≠ 0} :=
    Equiv.subtypeEquivRight fun i => by simp [S, eq_comm]
  rw [Fintype.card_congr e]
  exact Fintype.card_subtype_compl (fun i : κ => hG.eigenvalues i ≠ 0)

end PolynomialSystems
