import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction2.TernaryRowCompression

/-! # Sign tables with one row and one column per realized pattern -/

namespace PolynomialSystems

open Matrix

variable {X I : Type*} [Fintype X] [Fintype I]

/-- A compressed sign table represents all sample sign vectors and has an
invertible square matrix of selected sign queries. -/
structure CompressedSignTable (signs : X → I → SignType) where
  /-- The number of distinct sign patterns. -/
  size : ℕ
  /-- The sign pattern at each distinct-pattern index. -/
  pattern : Fin size → I → SignType
  /-- The ternary exponent of each test in a selected query. -/
  query : Fin size → I → Fin 3
  /-- The distinct-pattern index of an input sign assignment. -/
  label : X → Fin size
  label_spec : ∀ x, pattern (label x) = signs x
  label_surjective : Function.Surjective label
  pattern_injective : Function.Injective pattern
  query_unit : IsUnit (ternaryQueryMatrix query pattern)

/-- The number of distinct sign patterns is at most the number of sample points. -/
theorem CompressedSignTable.size_le {signs : X → I → SignType} (T : CompressedSignTable signs) :
    T.size ≤ Fintype.card X := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective T.label T.label_surjective

private theorem atomCount_ne_zero_iff {A : Type*} (label : X → A) (a : A) :
    atomCount label a ≠ 0 ↔ ∃ x, label x = a := by
  classical
  simp only [atomCount, Nat.cast_ne_zero, Finset.card_ne_zero, Finset.filter_nonempty_iff,
    Finset.mem_univ, true_and]

/-- Division-free Cramer numerators detect exactly the empty columns of an
invertible sign-query system. -/
theorem cramer_query_eq_zero_iff {m : ℕ} (A : Matrix (Fin m) (Fin m) ℚ) (hA : IsUnit A)
    (label : X → Fin m) (j : Fin m) :
    A.cramer (fun i => ∑ x : X, A i (label x)) j = 0 ↔ atomCount label j = 0 := by
  let b := fun i => ∑ x : X, A i (label x)
  have hB : b = A.mulVec (atomCount label) := by
    funext i
    exact (matrix_mulVec_atomCount A label i).symm
  have hC : A.cramer b = A.det • atomCount label := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr hA
    rw [Matrix.mulVec_cramer, Matrix.mulVec_smul, ← hB]
  have hdet : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  have h := congrFun hC j
  change A.cramer b j = A.det * atomCount label j at h
  rw [show (fun i => ∑ x : X, A i (label x)) = b from rfl, h, mul_eq_zero, or_iff_right hdet]

end PolynomialSystems
