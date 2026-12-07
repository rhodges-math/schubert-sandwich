
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic

/-! # Common roots and padded Sylvester determinants -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

/-- Two complex polynomials are coprime exactly when they have no common complex root. -/
theorem isCoprime_iff_no_common_complex_root (f g : ℂ[X]) :
    IsCoprime f g ↔ ¬ ∃ z, f.eval z = 0 ∧ g.eval z = 0 := by
  constructor
  · rintro ⟨u, v, huv⟩ ⟨z, hf, hg⟩
    have h := congrArg (eval z) huv
    simp [hf, hg] at h
  · intro h
    rw [← EuclideanDomain.gcd_isUnit_iff, Polynomial.isUnit_iff_degree_eq_zero]
    by_contra hd
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (EuclideanDomain.gcd f g) hd
    exact h ⟨z, eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_left f g) hz,
      eval_eq_zero_of_dvd_of_eval_eq_zero (EuclideanDomain.gcd_dvd_right f g) hz⟩

private theorem resultant_padding_right_eq_zero_iff {f g : ℂ[X]} {n : ℕ}
    (hn : 0 < n) (hf : f.natDegree = n) (hg : g.natDegree ≤ n) :
    f.resultant g n n = 0 ↔ ∃ z, f.eval z = 0 ∧ g.eval z = 0 := by
  have hf0 : f ≠ 0 := by
    intro hf0
    simp [hf0] at hf
    omega
  have hl : f.coeff n ≠ 0 := by
    rw [← hf, coeff_natDegree]
    exact mt leadingCoeff_eq_zero.mp hf0
  have hpad : f.resultant g n n = f.coeff n ^ (n - g.natDegree) * f.resultant g := by
    have hp := resultant_add_right_deg f g n g.natDegree (n - g.natDegree) le_rfl
    rw [Nat.add_sub_of_le hg] at hp
    rwa [hf]
  rw [hpad, mul_eq_zero, or_iff_right (pow_ne_zero _ hl), resultant_eq_zero_iff]
  simp [hf0, isCoprime_iff_no_common_complex_root]

/-- When one equation has the full declared degree, padding both blocks of a Sylvester
matrix detects exactly the common complex roots. -/
theorem paddedResultant_eq_zero_iff_commonRoot {f g : ℂ[X]} {n : ℕ} (hn : 0 < n)
    (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n)
    (hfull : f.natDegree = n ∨ g.natDegree = n) :
    f.resultant g n n = 0 ↔ ∃ z, f.eval z = 0 ∧ g.eval z = 0 := by
  rcases hfull with h | h
  · exact resultant_padding_right_eq_zero_iff hn h hg
  · rw [resultant_comm, mul_eq_zero, or_iff_right (pow_ne_zero _ (by norm_num)),
      resultant_padding_right_eq_zero_iff hn h hf]
    simp only [and_comm]

end PolynomialSystems
