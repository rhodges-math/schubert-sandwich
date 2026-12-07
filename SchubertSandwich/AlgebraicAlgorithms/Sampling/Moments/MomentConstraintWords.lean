import SchubertSandwich.PolynomialSystems.Elimination.DiagonalMomentPolynomials
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Convolution
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatSum
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames

/-! # Sparse literal words for the stationarity deformation -/

namespace PolynomialSystems

open MvPolynomial

/-- Each pure spatial power contributes to its reserved radix coefficient. -/
def diagonalMomentWord (n base d a index : ℕ) : ℕ :=
  (if index = 0 then 1 else 0) +
    ∑ i ∈ Finset.range n, if index = d * base ^ i then a ^ (i + 1) else 0

/-- The diagonal moment word is the corresponding coefficient of the radix-encoded moment
constraint. -/
theorem diagonalMomentWord_coeff (n base d a index : ℕ) :
    (radixPolynomial base (diagonalMomentConstraint d (a : ℤ) : MvPolynomial (Fin n)
      ℤ)).coeff index =
      (diagonalMomentWord n base d a index : ℤ) := by
  have hX (i : Fin n) : radixPolynomial base (X i : MvPolynomial (Fin n) ℤ) =
      Polynomial.X ^ (base ^ i.val) := eval₂Hom_X' _ _ _
  have hC (a : ℤ) : radixPolynomial base (C a : MvPolynomial (Fin n) ℤ) = Polynomial.C a :=
    eval₂Hom_C _ _ _
  simp only [diagonalMomentConstraint, diagonalMomentWord, map_add, map_one, map_sum, map_mul,
    map_pow, hX, hC, ← pow_mul, Polynomial.coeff_add, Polynomial.coeff_one,
    Polynomial.finsetSum_coeff, Nat.cast_add, Nat.cast_sum,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Nat.cast_pow]
  simp only [← map_pow Polynomial.C, Polynomial.coeff_C_mul_X_pow]
  congr 1
  calc
    _ = ∑ i : Fin n, if index = d * base ^ i.val then (a : ℤ) ^ (i.val + 1) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Nat.mul_comm]
    _ = _ := Fin.sum_univ_eq_sum_range
      (fun i => if index = d * base ^ i then (a : ℤ) ^ (i + 1) else 0) n

end PolynomialSystems

namespace RelativizedClasses

open PolynomialSystems Complexity Encodings

/-- The binary directory supplies moment constraint words from the exponent address and bounded
scale. -/
theorem diagonalMomentWord_directory {n base d a index A : List Bool → ℕ}
    (hn : UnaryFn n) (hb : DirectoryNat base) (hd : DirectoryNat d) (ha : DirectoryNat a)
    (hi : DirectoryNat index) (hA : UnaryFn A) (haBound : ∀ x, a x ≤ 2 ^ A x) :
    DirectoryNat (fun x => diagonalMomentWord (n x) (base x) (d x) (a x) (index x)) := by
  let term (x : List Bool) (i : ℕ) :=
    if i < n x ∧ index x = d x * base x ^ i then a x ^ (i + 1) else 0
  have hTerm : DirectoryNat (fun z => term (pairFst z) (pairSnd z).length) := by
    let i := UnaryFn.index
    let idx := DirectoryNat.ofUnary i
    let order := (hd.comp pairFst_mem_FP).mul ((hb.comp pairFst_mem_FP).powUnary i)
    exact DirectoryNat.branch ((idx.lt (DirectoryNat.ofUnary (hn.comp pairFst_mem_FP))).and
      ((hi.comp pairFst_mem_FP).eq order))
      ((ha.comp pairFst_mem_FP).powUnary (i.add (.const 1))) (.constant 0)
  have hFit (x : List Bool) (i : ℕ) : term x i < 2 ^ ((A x + 1) * (n x + 1)) := by
    unfold term
    split
    · rename_i h
      have ha' : a x ^ (i + 1) ≤ 2 ^ (A x * (i + 1)) := by
        rw [pow_mul]
        exact Nat.pow_le_pow_left (haBound x) _
      apply ha'.trans_lt
      apply Nat.pow_lt_pow_right (by decide : 1 < 2)
      have hNat := Nat.mul_le_mul_left (A x) (Nat.succ_le_of_lt h.1)
      nlinarith
    · exact Nat.two_pow_pos _
  have hSum := DirectoryNat.sumUnary hn ((hA.add (.const 1)).mul (hn.add (.const 1))) hTerm hFit
  let head := DirectoryNat.branch (hi.eq (.constant 0)) (.constant 1) (.constant 0)
  refine (head.add hSum).congr fun x => ?_
  unfold diagonalMomentWord
  congr 1
  apply Finset.sum_congr rfl
  intro i h
  simp only [term, Finset.mem_range.mp h, true_and]

end RelativizedClasses
