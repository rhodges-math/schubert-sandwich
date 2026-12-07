import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdTreeSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.Depth

/-! # Compact depth of the repeated coefficient-system reductions -/

namespace RelativizedClasses

open Complexity

private theorem firstPassingDepth (q : ℕ) : (firstPassingSchedule q).depth = q + 3 := by
  change 0 + (1 + q) + 2 = _
  omega

private theorem maskedBankDepth (q bits : ℕ) : (maskedBankSchedule q bits).depth = q + 2 := by
  change (0 + (1 + q)) + (1 + 0) = _
  omega

private theorem remainderDeterminantBankDepth (q size a b j : ℕ) :
    (remainderDeterminantBank q size a b j).depth =
      3 + (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q size).depth := by
  change 0 + (1 + (0 + (1 + (0 + (1 + (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q
    size).depth))))) = _
  omega

private theorem remainderCandidateDepth_unary {q size a b j : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) :
    UnaryFn (fun x => (remainderCandidateSchedule (q x) (size x) (a x) (b x) (j x)).depth) := by
  let c := UnaryFn.const
  let source := fun x => remainderDeterminantBank (q x) (size x) (a x) (b x) (j x)
  let route := fun x => wordProductFactorRoute (q x)
    (remainderNumeratorOperand (q x) (size x) (a x) (b x) (j x))
  have hSource : UnaryFn (fun x => (source x).depth) :=
    ((c 3).add (PolynomialSystems.Berkowitz.berkowitzDeterminantDepth_unary hq hs)).of_eq
      fun x => (remainderDeterminantBankDepth (q x) (size x) (a x) (b x) (j x)).symm
  exact (wordProductSumsDepth_unary hq hSource route).add ((c 1).add hq)

private theorem integerGcdFixedDegrees_depth (q size a b : ℕ) :
    (integerGcdFixedDegrees q size a b).depth =
      (remainderCandidateSchedule q size a b 0).depth + 2 * q + 9 := by
  change (0 + (1 + (0 + (1 + (remainderCandidateSchedule q size a b 0).depth))) +
    (1 + (firstPassingSchedule q).depth)) +
      (1 + (maskedBankSchedule q (2 ^ q * 2 ^ q)).depth) = _
  rw [firstPassingDepth, maskedBankDepth]
  omega

private theorem pairDegreeMaskDepth (q : ℕ) : (pairDegreeMaskSchedule q).depth = 2 * q + 7 := by
  change 0 + (1 + ((q + (1 + (0 + (1 + (firstPassingSchedule q).depth)))) + (1 + 0))) = _
  rw [firstPassingDepth]
  omega

/-- Degree routing and parallel determinant arithmetic have unary-computable depth. -/
theorem integerGcdDepth_unary {q size : List Bool → ℕ} (hq : UnaryFn q) (hs : DirectoryNat size) :
    UnaryFn (fun x => (integerGcdSchedule (q x) (size x)).depth) := by
  let a := fun x => 0 / (2 ^ q x)
  let b := fun x => 0 % (2 ^ q x)
  let c := UnaryFn.const
  let hC := remainderCandidateDepth_unary (a := a) (b := b) (j := fun _ => 0) hq hs
  apply (hC.add (((c 6).mul hq).add (c 23))).of_eq
  intro x
  let W := (integerGcdFixedDegrees (q x) (size x) (a x) (b x)).depth
  let M := (pairDegreeMaskSchedule (q x)).depth
  let B := (maskedBankSchedule (q x + q x) (2 ^ q x * 2 ^ q x)).depth
  change (remainderCandidateSchedule (q x) (size x) (a x) (b x) 0).depth +
      (6 * q x + 23) = (((0 + (1 + (0 + (1 + W)))) + (1 + M)) + (1 + 0)) + (1 + B)
  have hW : W = (remainderCandidateSchedule (q x) (size x) (a x) (b x) 0).depth + 2 * q x + 9 :=
    integerGcdFixedDegrees_depth (q x) (size x) (a x) (b x)
  have hM : M = 2 * q x + 7 := pairDegreeMaskDepth (q x)
  have hB : B = (q x + q x) + 2 := maskedBankDepth (q x + q x) _
  rw [hW, hM, hB]
  omega

/-- A balanced factor bank runs a fixed number of the certified binary reductions. -/
theorem integerGcdTreeDepth_unary {q size t : List Bool → ℕ} (hq : UnaryFn q)
    (hs : DirectoryNat size) (ht : UnaryFn t) :
    UnaryFn (fun x => (integerGcdTreeSchedule (q x) (size x) (t x)).depth) := by
  exact (UnaryFn.const 0).add (ht.mul ((integerGcdDepth_unary hq hs).add (UnaryFn.const 1)))

end RelativizedClasses
