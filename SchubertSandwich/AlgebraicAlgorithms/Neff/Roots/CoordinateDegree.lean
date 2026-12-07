
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.CoordinateResultant

/-! # Degree bound for the Sylvester coordinate polynomials -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

private theorem coordinate_coefficient_natDegree_le (p : ℤ[X]) (n r : ℕ)
    (coord : RootCoordinate) (imag : Bool) :
    ((rootCoordinateEquation p n coord imag).coeff r).natDegree ≤ n - r := by
  simp only [rootCoordinateEquation, finsetSum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply natDegree_sum_le_of_forall_le
  intro k hk
  have hjn := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hkj := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  rw [coeff_monomial]
  split
  · rename_i hr
    refine (natDegree_monomial_le _).trans ?_
    cases coord <;> simp only [RootCoordinate.outerDegree, RootCoordinate.innerDegree] at hr ⊢ <;>
      omega
  · simp

private def columnShift {n : ℕ} (j : Fin (n + n)) : ℕ :=
  j.addCases Fin.val Fin.val

private theorem sylvester_natDegree_add_row_le (p : ℤ[X]) (n : ℕ)
    (coord : RootCoordinate) (i j : Fin (n + n))
    (h : (rootCoordinateEquation p n coord false).sylvester
      (rootCoordinateEquation p n coord true) n n i j ≠ 0) :
    ((rootCoordinateEquation p n coord false).sylvester
      (rootCoordinateEquation p n coord true) n n i j).natDegree + i.val ≤ n + columnShift j := by
  induction j using Fin.addCases with
  | left j =>
    simp only [sylvester, Matrix.of_apply, columnShift, Fin.addCases_left] at h ⊢
    split_ifs at h ⊢ with hpos
    all_goals try exact (h rfl).elim
    have hn := coordinate_coefficient_natDegree_le p n (i.val - j.val) coord true
    simp only [Set.mem_Icc] at hpos
    omega
  | right j =>
    simp only [sylvester, Matrix.of_apply, columnShift, Fin.addCases_right] at h ⊢
    split_ifs at h ⊢ with hpos
    all_goals try exact (h rfl).elim
    have hn := coordinate_coefficient_natDegree_le p n (i.val - j.val) coord false
    simp only [Set.mem_Icc] at hpos
    omega

private theorem sum_column_values (n : ℕ) :
    (∑ i : Fin (n + n), i.val) = (∑ i : Fin (n + n), columnShift i) + n * n := by
  simp only [Fin.sum_univ_add, columnShift, Fin.addCases_left, Fin.addCases_right,
    Fin.val_castAdd, Fin.val_natAdd, Finset.sum_add_distrib]
  simp
  ac_rfl

/-- Both determinant projections of a degree-`n` source polynomial have degree at most `n²`. -/
theorem rootCoordinateResultant_natDegree_le (p : ℤ[X]) (n : ℕ) (coord : RootCoordinate) :
    (rootCoordinateResultant p n coord).natDegree ≤ n * n := by
  let M := (rootCoordinateEquation p n coord false).sylvester
    (rootCoordinateEquation p n coord true) n n
  change M.det.natDegree ≤ _
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  apply (natDegree_smul_le _ _).trans
  by_cases h : ∀ i, M (σ i) i ≠ 0
  · refine (natDegree_prod_le _ _).trans ?_
    have hsum : (∑ i : Fin (n + n), ((M (σ i) i).natDegree + (σ i).val)) ≤
        ∑ i : Fin (n + n), (n + columnShift i) :=
      Finset.sum_le_sum fun i _ => sylvester_natDegree_add_row_le p n coord (σ i) i (h i)
    simp only [Finset.sum_add_distrib, Equiv.sum_comp σ Fin.val, sum_column_values] at hsum
    have hc : (∑ _ : Fin (n + n), n) = n * n + n * n := by
      simp [add_mul]
    rw [hc] at hsum
    omega
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (f := fun j => M (σ j) j) (Finset.mem_univ i) hi, natDegree_zero]
    exact Nat.zero_le _

end PolynomialSystems
