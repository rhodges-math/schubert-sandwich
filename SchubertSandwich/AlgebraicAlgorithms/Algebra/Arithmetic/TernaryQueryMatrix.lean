import SchubertSandwich.PolynomialSystems.Roadmaps.SignMoments
import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Construction.SignQueryTensor

/-! # Ternary sign-query systems and their tensor products -/

namespace PolynomialSystems

open Matrix
open scoped Kronecker

variable {α β X : Type*} [Fintype α] [Fintype β] [Fintype X]

/-- One row character of the sign-count system. -/
def ternaryCharacter {I : Type*} [Fintype I] (e : I → Fin 3) (s : I → SignType) : ℚ :=
  ∏ i, (signedInteger (s i) : ℚ) ^ (e i).val

/-- A ternary character on a disjoint union is the product of the characters on its two parts. -/
theorem ternaryCharacter_sumElim (e : α → Fin 3) (f : β → Fin 3)
    (s : α → SignType) (t : β → SignType) :
    ternaryCharacter (Sum.elim e f) (Sum.elim s t) = ternaryCharacter e s * ternaryCharacter
      f t := by
  simp only [ternaryCharacter, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

/-- A matrix of selected query rows and candidate sign patterns. -/
def ternaryQueryMatrix {I Row Col : Type*} [Fintype I]
    (queries : Row → I → Fin 3) (patterns : Col → I → SignType) : Matrix Row Col ℚ :=
  Matrix.of fun i j => ternaryCharacter (queries i) (patterns j)

/-- The column order for one polynomial is negative, zero, positive. -/
def ternarySign (i : Fin 3) : SignType :=
  match i.val with
  | 0 => .neg
  | 1 => .zero
  | _ => .pos

/-- The square query matrix for a single polynomial. -/
def leafQuery : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => (signedInteger (ternarySign j) : ℚ) ^ i.val

private def leafInverse : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun i j => ((indicatorCoefficient (ternarySign i) j : ℤ) : ℚ) / 2

/-- The three univariate sign queries uniquely recover the three masses. -/
theorem isUnit_leafQuery : IsUnit leafQuery := by
  refine ⟨⟨leafQuery, leafInverse, ?_, ?_⟩, rfl⟩
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [leafQuery, leafInverse, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three,
        ternarySign, signedInteger, indicatorCoefficient]
  · apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [leafQuery, leafInverse, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_three,
        ternarySign, signedInteger, indicatorCoefficient]

end PolynomialSystems
