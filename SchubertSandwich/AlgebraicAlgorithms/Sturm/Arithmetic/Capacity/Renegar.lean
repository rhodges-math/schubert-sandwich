import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Precision
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.AugmentedShapeCaps

/-! # Common Sturm arithmetic precision through the augmented Renegar prefix -/

namespace PolynomialSystems

open RelativizedClasses Complexity

/-- The augmented update grows coefficient width by one exponential factor per block. -/
theorem renegarAugmentedParameters_weight_le (limit stage : ℕ) (shape : RealQEShape) :
    let start := (renegarInitialBlockParameters shape).weight
    let E := renegarAugmentedProjectionExponent limit shape
    (renegarAugmentedParameters limit shape stage).weight ≤ (start + 1) * 2 ^ (stage *
      (E + 1)) := by
  intro start E
  induction stage with
  | zero =>
    simp only [renegarAugmentedParameters, Nat.zero_mul, pow_zero, Nat.mul_one]
    exact Nat.le_succ start
  | succ stage ih =>
    rw [renegarAugmentedParameters]
    let W := (renegarAugmentedParameters limit shape stage).weight
    let A := (start + 1) * 2 ^ (stage * (E + 1))
    have hA : 1 ≤ A := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
    have he : A * 2 ^ (E + 1) = (start + 1) * 2 ^ ((stage + 1) * (E + 1)) := by
      unfold A
      rw [Nat.add_mul stage 1 (E + 1), Nat.one_mul, pow_add (2 : ℕ) (stage * (E + 1)) (E + 1),
        Nat.mul_assoc]
    by_cases active : stage < shape.blocks.length
    · rw [ite_eq_left active]
      change (W + 1) * 2 ^ E ≤ _
      exact (weight_advance_le_of_le hA ih).trans_eq he
    · rw [ite_eq_right active]
      exact ih.trans ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans_eq he)

/-- The radix is shared by all coefficient grids along the prefix. -/
abbrev renegarSturmRadix (limit : ℕ) (shape : RealQEShape) : ℕ :=
  2 ^ renegarAugmentedProjectionExponent limit shape

/-- The binary size of the input weight and the stage growth determine the
common logarithmic bound on input weights. -/
abbrev renegarSturmInputWeightSize (limit : ℕ) (shape : RealQEShape) : ℕ :=
  ((renegarInitialBlockParameters shape).weight + 1).size +
    limit * (renegarAugmentedProjectionExponent limit shape + 1) + 1

/-- Reserve both the final output height and the largest augmented coefficient grid. -/
abbrev renegarSturmAddressBudget (limit : ℕ) (shape : RealQEShape) : ℕ :=
  let E := renegarAugmentedProjectionExponent limit shape
  renegarSturmInputWeightSize limit shape + E + E * (renegarBlockScale shape + 1)

/-- Reserve a Sturm word-address exponent equal to six times the address budget plus nine. -/
abbrev renegarSturmWordExponent (limit : ℕ) (shape : RealQEShape) : ℕ :=
  6 * renegarSturmAddressBudget limit shape + 9

/-- The same word exponent and radix certify each stage and each base-variable dimension. -/
theorem renegarAugmentedStage_sturm_capacity (limit stage : ℕ) (shape : RealQEShape) {vars : ℕ}
    (within : stage ≤ limit) (hVars : vars ≤ renegarBlockScale shape) :
    let t := renegarBlockScale shape
    let L := t ^ renegarAugmentedPower stage + 2
    let n := renegarBlockWidthFromRight shape stage
    let p := renegarAugmentedParameters limit shape stage
    SturmColumnPrecisionBounds (renegarSturmWordExponent limit shape) (renegarSturmRadix
      limit shape) vars
      (2 ^ samplingTarskiAddressExponent n p.evenDegree) (samplingSturmInputDegree n p.evenDegree
        p.degree)
      (samplingSturmInputWeight t L p.weight) (renegarSturmAddressBudget limit shape) := by
  intro t L n p
  let E := renegarAugmentedProjectionExponent limit shape
  let V := renegarSturmInputWeightSize limit shape
  let a := renegarSturmAddressBudget limit shape
  let H := samplingDimensionExponent t L
  have hN : n + 2 ≤ t := by
    have hi := renegarBlockWidthFromRight_le shape stage
    unfold n t renegarBlockScale RealQEShape.geometrySize
    omega
  have caps := renegarAugmentedParameters_shapeCaps limit stage shape
  have tests : WithinExponent L p.tests := caps.1.mono (Nat.le_add_right _ _)
  have degree : WithinExponent L p.degree := caps.2.mono (Nat.le_add_right _ _)
  have evenDegree : WithinExponent L p.evenDegree :=
    ((show WithinExponent 1 2 by decide).mul caps.2.succ).mono (by
      change 1 + (t ^ renegarAugmentedPower stage + 1) ≤ L
      unfold L
      omega)
  have hW := renegarAugmentedParameters_weight_le limit stage shape
  let start := (renegarInitialBlockParameters shape).weight + 1
  have hStart : WithinExponent start.size start := (Nat.lt_size_self _).le
  have hStage : WithinExponent (stage * (E + 1)) (2 ^ (stage * (E + 1))) := le_rfl
  have hWstage : WithinExponent (start.size + stage * (E + 1) + 1) (p.weight + 1) :=
    ((hStart.mul hStage).narrow hW).succ
  have hW' : WithinExponent V (p.weight + 1) := hWstage.mono
    (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ within) _) _)
  have hE : 512 * (H + 1) ≤ E := renegarAugmentedProjectionExponent_stage limit stage shape within
  have hFactor : 128 * (H + 2) ≤ 512 * (H + 1) := by
    rw [Nat.mul_add 128, Nat.mul_add 512, Nat.mul_one]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
  have hBase : 2 ^ (128 * (H + 2)) ≤ renegarSturmRadix limit shape :=
    Nat.pow_le_pow_right (by decide) (hFactor.trans hE)
  have hAddress : V + 512 * (H + 1) ≤ a :=
    (Nat.add_le_add_left hE _).trans (Nat.le_add_right _ _)
  have hGrid : WithinExponent a ((renegarSturmRadix limit shape) ^ (vars + 1)) := by
    change WithinExponent a ((2 ^ E) ^ (vars + 1))
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul_left E (Nat.succ_le_succ hVars)).trans (Nat.le_add_left _ _))
  exact samplingSturmColumn_precision hN tests evenDegree degree hW' hBase hAddress hGrid le_rfl

/-- The Sturm radix for the expanded quantifier-elimination header has a compact binary
computation. -/
theorem qeExpandedSturmRadix_field (limit : ℕ) :
    DirectoryNat (fun x => renegarSturmRadix limit (qeExpandedShape limit x)) :=
  DirectoryNat.twoPow (qeExpandedAugmentedExponent_unary limit)

/-- The reserved Sturm word exponent can be computed in unary from the expanded header. -/
theorem qeExpandedSturmWordExponent_unary (limit : ℕ) :
    UnaryFn (fun x => renegarSturmWordExponent limit (qeExpandedShape limit x)) := by
  let E := qeExpandedAugmentedExponent_unary limit
  let t := qeExpandedBlockScale_unary limit
  let init := (renegarAugmentedParameters_directory limit 0).2.2
  let V := (((init.add (DirectoryNat.constant 1)).size_unary).add ((UnaryFn.const limit).mul (E.add
    (.const 1)))).add
    (.const 1)
  let a := (V.add E).add (E.mul (t.add (.const 1)))
  exact ((UnaryFn.const 6).mul a).add (.const 9)

end PolynomialSystems
