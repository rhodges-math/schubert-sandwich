import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.DenseApproximation
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerReadout
import SchubertSandwich.RelativizedClasses.IndexedRootLiteralLength

/-! # Apply indexed readout to the complete fixed-precision root list -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The three paired parameters use only a constant multiple of their total binary size. -/
theorem RootApproximationData.shape_length_le (input : RootApproximationData) :
    input.shape.length ≤ 4 * input.parameterSize := by
  simp only [RootApproximationData.shape, RootApproximationData.parameterSize, pair_length,
    Nat.size_eq_bits_len]
  omega

/-- The output contains two signed dyadic coordinates per root. -/
def RootApproximationData.resultBits (input : RootApproximationData) : ℕ :=
  2 * input.degree * (input.numeratorBits + 1)

/-- Every requested root, coordinate and bit has an address in the canonical output word. -/
theorem RootApproximationData.bitIndex_lt (input : RootApproximationData) (root : Fin input.degree)
    (imag : Bool) (bit : Fin (input.numeratorBits + 1)) :
    input.bitIndex root imag bit < input.resultBits := by
  let n := input.numeratorBits + 1
  have hi : 2 * root.val + imag.toNat + 1 ≤ 2 * input.degree := by
    have hr := root.isLt
    cases imag
    · simp only [Bool.toNat_false, Nat.add_zero]
      omega
    · simp only [Bool.toNat_true]
      omega
  calc
    _ < (2 * root.val + imag.toNat) * n + n := Nat.add_lt_add_left bit.isLt _
    _ = (2 * root.val + imag.toNat + 1) * n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hi

/-- The indexed literal array is exactly the encoded dense coefficient stream. -/
def RootApproximationData.circuitInputs (input : RootApproximationData) (c : ParallelBitCircuit)
    (hl : c.literalCount = input.literals.length) : Fin c.literalCount → Bool :=
  fun j => input.literals.get (Fin.cast hl j)

/-- Listing the typed circuit inputs reproduces the original sign-and-magnitude literal word. -/
theorem RootApproximationData.circuitInputs_toList (input : RootApproximationData)
    (c : ParallelBitCircuit)
    (hl : c.literalCount = input.literals.length) :
    List.ofFn (input.circuitInputs c hl) = input.literals := by
  exact (List.ofFn_congr hl.symm input.literals.get).symm.trans (List.ofFn_get _)

/-- Fit readout space after substituting the root family's polynomial bound. -/
private theorem readoutScale_composition (scale size constant coefficient power spacePower : ℕ)
    (h : scale ≤ coefficient * size ^ power) :
    constant * scale ^ spacePower ≤ (constant * coefficient ^ spacePower) * size ^ (power *
      spacePower) :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)).trans_eq (by rw [mul_pow, pow_mul, mul_assoc])

/-- A checked layer family for the exact list supplies the indexed machine, with
all ordered approximation clauses from the dyadic list proof. -/
theorem neffIndexedRootApproximation_of_family
    (family : ParallelBitFamily) (directory : PolynomialSpaceUniform family)
    (coefficient power : ℕ) (hpositive : 0 < coefficient)
    (inputFit : ∀ input : RootApproximationData, (family input.shape).literalCount
      = input.literals.length)
    (outputFit : ∀ input : RootApproximationData, (family input.shape).resultCount
      = input.resultBits)
    (cost : ∀ input : RootApproximationData, readoutWorkspaceScale (family input.shape)
      input.shape ≤
      coefficient * input.parameterSize ^ power)
    (evaluates : ∀ (input : RootApproximationData) (i : Fin input.degree) (imag : Bool)
      (bit : Fin (input.numeratorBits + 1)),
      (family input.shape).eval (input.circuitInputs _ (inputFit input))
        ⟨input.bitIndex i imag bit, (outputFit input).symm ▸ input.bitIndex_lt i imag bit⟩ =
        (input.neffNumerators i).bit imag bit.val) :
    NeffIndexedRootApproximation := by
  obtain ⟨k, machine, constant, spacePower, hconstant, reads⟩ := polynomialSpaceIndexedReadout
    family directory
  refine ⟨RootApproximationData.neffNumerators, k, machine, constant * coefficient ^ spacePower,
    power * spacePower, Nat.mul_pos hconstant (Nat.pow_pos hpositive), ?_⟩
  intro input
  obtain ⟨roots, widths⟩ := input.neffNumerators_spec
  refine ⟨roots, widths, ?_⟩
  intro i imag bit
  let c := family input.shape
  let k : Fin c.resultCount := ⟨input.bitIndex i imag bit, (outputFit input).symm ▸
    input.bitIndex_lt i imag bit⟩
  let literals := input.circuitInputs c (inputFit input)
  have hread := reads input.shape literals k
  rw [input.circuitInputs_toList c (inputFit input)] at hread
  have he := evaluates input i imag bit
  change c.eval literals k = _ at he
  rw [he] at hread
  refine ⟨?_, hread.2⟩
  intro cfg hrun
  exact decisionWindow_mono (hread.1 cfg hrun) (readoutScale_composition
    (readoutWorkspaceScale c input.shape) input.parameterSize constant coefficient power spacePower
      (cost input))

end RelativizedClasses
