import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.AugmentedParameters

/-! # Static addresses through a fixed quantifier prefix -/

namespace PolynomialSystems

open RelativizedClasses Complexity

/-- Each round can square the logarithmic budget for the sparse query count. -/
def renegarAugmentedPower (stage : ℕ) : ℕ := 40 * 2 ^ stage - 39

/-- The power in the augmented resource bound doubles and increases by thirty-nine at each stage. -/
theorem renegarAugmentedPower_succ (stage : ℕ) :
    renegarAugmentedPower (stage + 1) = 2 * renegarAugmentedPower stage + 39 := by
  have h : 1 ≤ 2 ^ stage := Nat.one_le_of_lt (Nat.two_pow_pos _)
  unfold renegarAugmentedPower
  rw [pow_succ]
  omega

/-- The same shape-only allowance covers each weight update. -/
def renegarAugmentedProjectionExponent (limit : ℕ) (shape : RealQEShape) : ℕ :=
  renegarBlockScale shape ^ renegarAugmentedPower (limit + 1)

/-- Advance an active stage and hold the state in each unused stage. -/
def renegarAugmentedParameters (limit : ℕ) (shape : RealQEShape) : ℕ → RenegarBlockParameters
  | 0 => renegarInitialBlockParameters shape
  | stage + 1 =>
    let source := renegarAugmentedParameters limit shape stage
    if stage < shape.blocks.length then
      source.advanceAugmented (renegarBlockWidthFromRight shape stage)
        (renegarAugmentedProjectionExponent limit shape)
    else source

/-- For a fixed block limit the augmented projection exponent has a polynomial-time unary
encoding. -/
theorem qeExpandedAugmentedExponent_unary (limit : ℕ) :
    UnaryFn (fun x => renegarAugmentedProjectionExponent limit (qeExpandedShape limit x)) :=
  (qeExpandedBlockScale_unary limit).pow_const (renegarAugmentedPower (limit + 1))

/-- Each intermediate count, degree and width has a compact address computation. -/
theorem renegarAugmentedParameters_directory (limit stage : ℕ) :
    RenegarBlockParameters.HasDirectory
      (fun x => renegarAugmentedParameters limit (qeExpandedShape limit x) stage) := by
  induction stage with
  | zero =>
    let s := DirectoryNat.ofUnary (qeExpandedBlockScale_unary limit)
    exact ⟨DirectoryNat.ofUnary (qeExpandedAtoms_unary limit), DirectoryNat.ofUnary
      (qeExpandedDegree_unary limit),
      (qeExpandedWidth_directory limit).add (s.mul s)⟩
  | succ stage ih =>
    have step := ih.advanceAugmented (qeExpandedWidthFromRight_unary limit stage)
      (qeExpandedAugmentedExponent_unary limit)
    have active := qeExpandedStageActive_fpPred limit stage
    refine ⟨(DirectoryNat.branch active step.1 ih.1).congr ?_,
      (DirectoryNat.branch active step.2.1 ih.2.1).congr ?_,
      (DirectoryNat.branch active step.2.2 ih.2.2).congr ?_⟩ <;>
      intro packet <;>
      by_cases h : stage < (qeExpandedShape limit packet).blocks.length <;>
      simp only [renegarAugmentedParameters, h, ite_true, ite_false]

end PolynomialSystems
