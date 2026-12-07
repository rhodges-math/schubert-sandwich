import SchubertSandwich.Permanents.SignedPermanentCofactor

/-!
# The two-row expansion of a four-column port block

Two rows supported on the last four columns expand into twelve ordered minors. Reversing the
order of the same two deleted columns preserves each minor's permanent.
-/

namespace Permanents

open Finset

/-- Remove the first two rows and two selected columns of the final four-column block. -/
def twoRowMinor {R : Type*} {n : ℕ}
    (A : Matrix (Fin (n + 4)) (Fin (n + 4)) R) (first : Fin 4) (second : Fin 3) :
    Matrix (Fin (n + 2)) (Fin (n + 2)) R :=
  A.submatrix (fun i => i.succ.succ) fun j =>
    (Fin.natAdd n first).succAbove ((Fin.natAdd n second).succAbove j)

/-- Two rows supported on the last four columns have this explicit ordered-minor expansion. -/
theorem permanent_expand_two_lastFour {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n + 4)) (Fin (n + 4)) R)
    (hzeroFirst : ∀ i : Fin n, A 0 (Fin.castAdd 4 i) = 0)
    (hzeroSecond : ∀ i : Fin n, A 1 (Fin.castAdd 4 i) = 0) :
    Matrix.permanent A = ∑ first : Fin 4, ∑ second : Fin 3,
      A 0 (Fin.natAdd n first) * A 1 (Fin.natAdd n (first.succAbove second)) *
        Matrix.permanent (twoRowMinor A first second) := by
  rw [permanent_expand_lastColumns (n := n) (k := 3) A hzeroFirst]
  apply Finset.sum_congr rfl
  intro first _
  have hzero : ∀ i : Fin n,
      (A.submatrix Fin.succ (Fin.natAdd n first).succAbove) 0 (Fin.castAdd 3 i) = 0 := by
    intro i
    change A (Fin.succ 0) ((Fin.natAdd n first).succAbove (Fin.castAdd 3 i)) = 0
    rw [succAbove_natAdd_castAdd]
    simpa only [Fin.succ_zero_eq_one] using hzeroSecond i
  rw [permanent_expand_lastColumns (n := n) (k := 2) _ hzero, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro second _
  simp only [Matrix.submatrix, Matrix.of_apply, Fin.succ_zero_eq_one,
    succAbove_natAdd, twoRowMinor, mul_assoc]

/-- Reversing the same pair of deleted columns preserves the remaining permanent. -/
theorem permanent_twoRowMinor_reverse {R : Type*} [CommSemiring R] {n : ℕ}
    (A : Matrix (Fin (n + 4)) (Fin (n + 4)) R) (first otherFirst : Fin 4)
    (second otherSecond : Fin 3)
    (hfirst : first.succAbove second = otherFirst)
    (hsecond : otherFirst.succAbove otherSecond = first) :
    Matrix.permanent (twoRowMinor A first second) =
      Matrix.permanent (twoRowMinor A otherFirst otherSecond) := by
  apply permanent_cols_same_range (fun i j => A i.succ.succ j)
    (fun j => (Fin.natAdd n first).succAbove ((Fin.natAdd n second).succAbove j))
    (fun j => (Fin.natAdd n otherFirst).succAbove ((Fin.natAdd n otherSecond).succAbove j))
    (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective)
    (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective)
  rw [succAbove_comp_range, succAbove_comp_range]
  simp only [succAbove_natAdd, hfirst, hsecond]
  ext value
  exact and_comm

end Permanents
