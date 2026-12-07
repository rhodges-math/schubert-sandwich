import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Degree control under resultant elimination -/

namespace PolynomialSystems

open Finset Polynomial

/-- The degree of a determinant is bounded by the dimension times a
common entry degree bound. -/
theorem natDegree_det_le {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι (Polynomial R)) {bound : ℕ}
    (hA : ∀ i j, (A i j).natDegree ≤ bound) :
    A.det.natDegree ≤ Fintype.card ι * bound := by
  classical
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro perm _
  apply (natDegree_smul_le _ _).trans
  refine (natDegree_prod_le _ _).trans ?_
  calc
    ∑ i, (A (perm i) i).natDegree ≤ ∑ _i : ι, bound :=
      sum_le_sum fun i _ => hA (perm i) i
    _ = _ := by simp

/-- Coefficient degree bounds pass through the Sylvester determinant. -/
theorem natDegree_resultant_le {R : Type*} [CommRing R]
    (f g : Polynomial (Polynomial R)) (m n : ℕ) {bound : ℕ}
    (hf : ∀ i, (f.coeff i).natDegree ≤ bound)
    (hg : ∀ i, (g.coeff i).natDegree ≤ bound) :
    (f.resultant g m n).natDegree ≤ (m + n) * bound := by
  have hentries : ∀ i j, ((Polynomial.sylvester f g m n) i j).natDegree ≤ bound := by
    intro i j
    induction j using Fin.addCases <;>
      simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right, Fin.addCases_left]
    all_goals split_ifs <;> first | exact hf _ | exact hg _ | simp
  simpa [Polynomial.resultant] using natDegree_det_le (Polynomial.sylvester f g m n) hentries

/-- A common root forces a resultant with compatible positive dimension to vanish. -/
theorem resultant_eq_zero_of_eval_eq_zero {R : Type*} [CommRing R]
    (f g : Polynomial R) {m n : ℕ} (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n)
    (hsize : m ≠ 0 ∨ n ≠ 0) {x : R} (hx : f.eval x = 0) (hy : g.eval x = 0) :
    f.resultant g m n = 0 := by
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant f g hf hg hsize
  have h := congrArg (eval x) hpq
  simpa [hx, hy] using h.symm

end PolynomialSystems
