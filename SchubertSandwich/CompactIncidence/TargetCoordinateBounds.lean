import SchubertSandwich.CompactIncidence.SchubertMap

/-! # Entry bounds in imaginary-Hermitian coordinates -/

namespace CompactIncidence

open Matrix Schubert.FinPermutation
open scoped BigOperators

private theorem norm_unitary_entry_le_one {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (i j : Fin n) : ‖U i j‖ ≤ 1 := by
  have hU' := Unitary.star_mul_self_of_mem hU
  have hsum := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M j j) hU'
  change (∑ k, star (U k j) * U k j) = (1 : Matrix (Fin n) (Fin n) ℂ) j j at hsum
  simp only [Matrix.one_apply_eq] at hsum
  have hterm (k : Fin n) : star (U k j) * U k j = (Complex.normSq (U k j) : ℂ) :=
    Complex.normSq_eq_conj_mul_self.symm
  simp only [hterm, ← Complex.ofReal_sum, ← Complex.ofReal_one, Complex.ofReal_inj] at hsum
  have hn : Complex.normSq (U i j) ≤ 1 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (U k j)) (Finset.mem_univ i)
  rw [Complex.normSq_eq_norm_sq] at hn
  nlinarith [norm_nonneg (U i j)]

private theorem abs_imaginaryHermitian_entries_le {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ unitaryGroup (Fin n) ℂ) (i j : Fin n) :
    |(imaginaryHermitian U i j).re| ≤ 1 ∧ |(imaginaryHermitian U i j).im| ≤ 1 := by
  have hre (i j : Fin n) :=
    (Complex.abs_re_le_norm (U i j)).trans (norm_unitary_entry_le_one hU i j)
  have him (i j : Fin n) :=
    (Complex.abs_im_le_norm (U i j)).trans (norm_unitary_entry_le_one hU i j)
  constructor
  · rw [imaginaryHermitian_re, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := (abs_add_le (U i j).im (U j i).im).trans (add_le_add (him i j) (him j i))
    linarith
  · rw [imaginaryHermitian_im, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h := (abs_sub (U j i).re (U i j).re).trans (add_le_add (hre j i) (hre i j))
    linarith

end CompactIncidence
