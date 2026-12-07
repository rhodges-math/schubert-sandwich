import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.CircuitReadout

/-! # Compact shape parameters and padded widths for the root-list circuit -/

namespace RelativizedClasses

open Complexity

/-- Binary shape parser for the coefficient degree. -/
def neffShapeDegree (shape : List Bool) : ℕ := Nat.fromBitsLE (pairFst shape)

/-- Binary shape parser for the input coefficient magnitude width. -/
def neffShapeCoefficientBits (shape : List Bool) : ℕ := Nat.fromBitsLE (pairFst (pairSnd shape))

/-- Binary shape parser for the requested output precision. -/
def neffShapePrecision (shape : List Bool) : ℕ := Nat.fromBitsLE (pairSnd (pairSnd shape))

/-- The first component of a canonical shape packet decodes to the polynomial degree. -/
@[simp] theorem neffShapeDegree_code (input : RootApproximationData) :
    neffShapeDegree input.shape = input.degree := by
  simp only [RootApproximationData.shape, neffShapeDegree, pairFst_pair, Nat.fromBitsLE_bits]

/-- The first nested field of a canonical shape packet decodes to the input coefficient magnitude
width. -/
@[simp] theorem neffShapeCoefficientBits_code (input : RootApproximationData) :
    neffShapeCoefficientBits input.shape = input.coefficientBits := by
  simp only [RootApproximationData.shape, neffShapeCoefficientBits, pairFst_pair, pairSnd_pair,
    Nat.fromBitsLE_bits]

/-- The last field of a canonical shape packet decodes to the requested output precision. -/
@[simp] theorem neffShapePrecision_code (input : RootApproximationData) :
    neffShapePrecision input.shape = input.precision := by
  simp only [RootApproximationData.shape, neffShapePrecision, pairSnd_pair, Nat.fromBitsLE_bits]

/-- Read the degree numeral by projecting the first component of the shape packet. -/
theorem neffShapeDegree_directory : DirectoryNat neffShapeDegree :=
  DirectoryNat.read pairFst_mem_FP

/-- Read the coefficient width by projecting the first field of the nested shape packet. -/
theorem neffShapeCoefficientBits_directory : DirectoryNat neffShapeCoefficientBits :=
  DirectoryNat.read (mem_FP_comp pairSnd_mem_FP pairFst_mem_FP)

/-- Read the precision by projecting the final field of the nested shape packet. -/
theorem neffShapePrecision_directory : DirectoryNat neffShapePrecision :=
  DirectoryNat.read (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP)

private theorem rootParameterSum_le (input : RootApproximationData) :
    input.degree + input.coefficientBits + input.precision + 1 ≤ 2 ^ (input.parameterSize + 1) := by
  let k := input.degree.size + input.coefficientBits.size + input.precision.size
  have hd : input.degree ≤ 2 ^ k :=
    (Nat.size_le.mp le_rfl).le.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [k]; omega))
  have hm : input.coefficientBits ≤ 2 ^ k :=
    (Nat.size_le.mp le_rfl).le.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [k]; omega))
  have hp : input.precision ≤ 2 ^ k :=
    (Nat.size_le.mp le_rfl).le.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [k]; omega))
  have h₁ : 1 ≤ 2 ^ k := Nat.two_pow_pos _
  have h₂ : input.parameterSize + 1 = k + 2 := by
    simp [k, RootApproximationData.parameterSize]; omega
  rw [h₂, pow_add]
  norm_num
  omega

end RelativizedClasses
