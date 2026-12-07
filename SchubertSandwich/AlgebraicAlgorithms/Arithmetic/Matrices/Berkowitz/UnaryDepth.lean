import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Directory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Size
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderCorrect

/-! # Unary depth of the determinant schedules -/

namespace PolynomialSystems.Berkowitz

open Complexity RelativizedClasses

/-- Modular subtraction has depth `2 * q + 10`. -/
theorem wordSubtractSchedule_depth (q : ℕ) : (wordSubtractSchedule q).depth = 2 * q + 10 := by
  change 0 + (1 + (carryAdderSchedule q).depth) + (1 + 0) = _
  rw [carryAdder_depth]
  omega

/-- Determinant depth can be written in unary on a compact shape request. -/
theorem berkowitzDeterminantDepth_unary {q n : List Bool → ℕ} (hq : UnaryFn q)
    (hn : DirectoryNat n) :
    UnaryFn (fun x => (berkowitzDeterminantSchedule (q x) (n x)).depth) := by
  let u2 := UnaryFn.const 2
  let u1 := UnaryFn.const 1
  let u6 := UnaryFn.const 6
  let hSub := (u2.mul hq).add (UnaryFn.const 10)
  let hMul := u6.add (u2.mul (hq.mul ((u2.mul hq).add (UnaryFn.const 9))))
  let hMoment := u1.add ((hq.add u1).mul hMul)
  let hColumn := hMoment.add (u1.add hSub)
  let hCoeff := hColumn.add (u1.add (hq.mul hMul))
  have he : FPPred (fun x => Even (n x)) :=
    ((hn.mod (DirectoryNat.constant 2)).eq (DirectoryNat.constant 0)).of_iff
      (fun _ => (even_iff_two_dvd.trans Nat.dvd_iff_mod_eq_zero).symm)
  let hTail := UnaryFn.ite he (UnaryFn.const 0) hSub
  refine (hCoeff.add (u1.add hTail)).of_eq fun x => ?_
  let A := 6 + 2 * (q x * (2 * q x + 9))
  let B := 2 * q x + 10
  change 1 + (q x + 1) * A + (1 + B) + (1 + q x * A) +
    (1 + (if Even (n x) then 0 else B)) = _
  unfold berkowitzDeterminantSchedule
  by_cases h : Even (n x)
  · rw [ite_eq_left h, ite_eq_left h]
    change _ = 0 + (1 + (momentGridBank (q x)).depth) + (1 + (wordSubtractSchedule (q x)).depth) +
      (1 + (matrixProductBank (q x) (q x)).depth) + (1 + 0)
    rw [matrixProductBank_depth, matrixProductBank_depth, wordSubtractSchedule_depth, Nat.zero_add]
  · rw [ite_eq_right h, ite_eq_right h]
    change _ = 0 + (1 + (momentGridBank (q x)).depth) + (1 + (wordSubtractSchedule (q x)).depth) +
      (1 + (matrixProductBank (q x) (q x)).depth) + (1 + (wordSubtractSchedule (q x)).depth)
    rw [matrixProductBank_depth, matrixProductBank_depth, wordSubtractSchedule_depth, Nat.zero_add]

end PolynomialSystems.Berkowitz
