import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.BlockParametersAgreement

/-! # Addresses of the coefficient fibers after each quantified block -/

namespace PolynomialSystems

open Complexity RelativizedClasses

private theorem remainingCount_succ (shape : RealQEShape) (stage : ℕ) :
    quantifiedVariableCount (renegarRemainingBlocks shape (stage + 1)) =
      quantifiedVariableCount (renegarRemainingBlocks shape stage) -
        renegarBlockWidthFromRight shape stage := by
  by_cases active : stage < shape.blocks.length
  · rw [renegarRemainingBlocks_snoc shape active, quantifiedVariableCount_snoc,
      renegarBlockWidthFromRight_eq shape active, Nat.add_sub_cancel]
  · have h : shape.blocks.length ≤ stage := Nat.le_of_not_gt active
    simp [renegarRemainingBlocks, renegarBlockWidthFromRight, active,
      Nat.sub_eq_zero_of_le h, Nat.sub_eq_zero_of_le (h.trans (Nat.le_succ _))]

/-- The blocks retained at any stage contain at most the original number of quantified variables. -/
theorem renegarRemainingVariables_le (shape : RealQEShape) (stage : ℕ) :
    quantifiedVariableCount (renegarRemainingBlocks shape stage) ≤ quantifiedVariableCount
      shape.blocks := by
  induction stage with
  | zero => simp [renegarRemainingBlocks]
  | succ stage ih =>
    rw [remainingCount_succ]
    exact (Nat.sub_le _ _).trans ih

/-- Read the remaining dimension using only the input block widths. -/
theorem qeExpandedRemainingVariables_directory (limit stage : ℕ) :
    DirectoryNat (fun x => quantifiedVariableCount (renegarRemainingBlocks (qeExpandedShape limit
      x) stage)) := by
  induction stage with
  | zero =>
    refine (DirectoryNat.ofUnary (qeExpandedVariables_unary limit)).congr fun x => ?_
    simp [renegarRemainingBlocks]
  | succ stage ih =>
    exact (ih.sub (DirectoryNat.ofUnary (qeExpandedWidthFromRight_unary limit stage))).congr
      fun x => (remainingCount_succ (qeExpandedShape limit x) stage).symm

/-- Removing blocks never increases the unary address budget. -/
theorem qeExpandedRemainingVariables_unary (limit stage : ℕ) :
    UnaryFn (fun x => quantifiedVariableCount (renegarRemainingBlocks (qeExpandedShape limit
      x) stage)) := by
  refine (UnaryFn.fromBitsLE_of_le (qeExpandedRemainingVariables_directory limit stage)
    (qeExpandedVariables_unary limit) (fun x => ?_)).of_eq ?_
  · rw [Nat.fromBitsLE_bits]
    exact renegarRemainingVariables_le (qeExpandedShape limit x) stage
  · intro x
    rw [Nat.fromBitsLE_bits]

end PolynomialSystems
