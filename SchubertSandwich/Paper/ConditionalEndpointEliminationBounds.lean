import SchubertSandwich.AlgebraicAlgorithms.Renegar.UniformComplete

/-! # Elimination bounds for endpoint formulas with long integer coefficients -/

namespace Sandwich

open PolynomialSystems RelativizedClasses

/-- The bounds with exponents in the shifted rank `n + 2`. -/
private theorem shiftedEliminationBounds (geometryDegree widthDegree : ℕ) :
    ∃ (power resources : ℕ) (family : ParallelBitFamily), LogSpaceUniform family ∧
    ∀ (n L : ℕ) (input : RealQEFormula) (width : ℕ),
      input.blocks.length ≤ 1 → input.Fits 2 width →
      input.geometrySize 2 + 2 ≤ (n + 2) ^ geometryDegree →
      width + 1 ≤ L * (n + 2) ^ widthDegree →
      let maximum := 2 ^ ((n + 2) ^ (geometryDegree * power))
      let height := L * 2 ^ ((n + 2) ^ widthDegree + (n + 2) ^ (geometryDegree * power))
      let circuit := family (input.shape 2 width).wire
      let budget := input.geometrySize 2 + (width + 2).size + 2
      let literals := input.inputWord 2 width
      let factor := 2 ^ ((input.geometrySize 2 + 2) ^ power)
      circuit.depth ≤ budget ^ resources ∧ circuit.width ≤ 2 ^ (budget ^ resources) ∧
      ∃ (output : RealQEOutput) (lengthEq : literals.length = circuit.literalCount),
        output.Represents input ∧ output.flatten.length ≤ maximum ∧
        (∀ atom ∈ output.flatten, atom.polynomial.natDegree ≤ maximum ∧
          ∀ i, integerMagnitudeWidth (atom.polynomial.coeff i) ≤ height) ∧
        List.ofFn (fun i => circuit.eval (fun j => literals.get (Fin.cast lengthEq.symm j)) i) =
          output.outputWord factor width := by
  obtain ⟨power, resources, family, uniform, run⟩ := Schubert.renegarUniformQuantifierElimination 1
  refine ⟨power, resources, family, uniform, ?_⟩
  intro n L input width blocks fits geometry coeffs
  dsimp only
  obtain ⟨depth, gates, output, lengthEq, represents, bounds, evaluate⟩ :=
    run input 2 width blocks fits
  have factorBound : 2 ^ ((input.geometrySize 2 + 2) ^ power) ≤
      2 ^ ((n + 2) ^ (geometryDegree * power)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left geometry power)
  have heightBound : (width + 1) * 2 ^ ((input.geometrySize 2 + 2) ^ power) ≤
      L * 2 ^ ((n + 2) ^ widthDegree + (n + 2) ^ (geometryDegree * power)) := by
    rw [pow_add, ← Nat.mul_assoc]
    have hsmall : width + 1 ≤ L * 2 ^ ((n + 2) ^ widthDegree) :=
      coeffs.trans (Nat.mul_le_mul_left L Nat.lt_two_pow_self.le)
    exact Nat.mul_le_mul hsmall factorBound
  refine ⟨depth, gates, output, lengthEq, represents, bounds.2.1.trans factorBound, ?_, evaluate⟩
  intro atom hatom
  obtain ⟨degree, coefficient⟩ := bounds.2.2 atom hatom
  exact ⟨degree.trans factorBound, fun i => (coefficient i).trans heightBound⟩

private theorem shifted_le_pow {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : (n + 2) ^ k ≤ n ^ (2 * k) := by
  have h : n + 2 ≤ n ^ 2 := by nlinarith
  rw [pow_mul]
  exact Nat.pow_le_pow_left h k

private theorem shifted_add_le_pow {n : ℕ} (hn : 2 ≤ n) (a b : ℕ) :
    (n + 2) ^ a + (n + 2) ^ b ≤ n ^ (2 * (a + b) + 1) := by
  have hpos : 0 < n := by omega
  have ha : (n + 2) ^ a ≤ n ^ (2 * (a + b)) :=
    (shifted_le_pow hn a).trans (Nat.pow_le_pow_right hpos (by omega))
  have hb : (n + 2) ^ b ≤ n ^ (2 * (a + b)) :=
    (shifted_le_pow hn b).trans (Nat.pow_le_pow_right hpos (by omega))
  rw [pow_succ]
  calc (n + 2) ^ a + (n + 2) ^ b ≤ n ^ (2 * (a + b)) * 2 := by omega
    _ ≤ n ^ (2 * (a + b)) * n := Nat.mul_le_mul_left _ hn

/-- Display (6.27b). For one fixed exponent `a`, the elimination output has at most
`D = 2 ^ (n ^ a)` polynomials, each of degree at most `D`, with coefficients of bit length at
most `H = L * 2 ^ (n ^ a)`. The factor `L` enters only through the input coefficient width. The
same uniform family computes the output. -/
theorem conditionalEliminationBounds (geometryDegree widthDegree : ℕ) :
    ∃ (exponent power resources : ℕ) (family : ParallelBitFamily), LogSpaceUniform family ∧
    ∀ (n L : ℕ) (input : RealQEFormula) (width : ℕ), 2 ≤ n →
      input.blocks.length ≤ 1 → input.Fits 2 width →
      input.geometrySize 2 + 2 ≤ (n + 2) ^ geometryDegree →
      width + 1 ≤ L * (n + 2) ^ widthDegree →
      let D := 2 ^ (n ^ exponent)
      let H := L * 2 ^ (n ^ exponent)
      let circuit := family (input.shape 2 width).wire
      let budget := input.geometrySize 2 + (width + 2).size + 2
      let literals := input.inputWord 2 width
      let factor := 2 ^ ((input.geometrySize 2 + 2) ^ power)
      circuit.depth ≤ budget ^ resources ∧ circuit.width ≤ 2 ^ (budget ^ resources) ∧
      ∃ (output : RealQEOutput) (lengthEq : literals.length = circuit.literalCount),
        output.Represents input ∧ output.flatten.length ≤ D ∧
        (∀ atom ∈ output.flatten, atom.polynomial.natDegree ≤ D ∧
          ∀ i, integerMagnitudeWidth (atom.polynomial.coeff i) ≤ H) ∧
        List.ofFn (fun i => circuit.eval (fun j => literals.get (Fin.cast lengthEq.symm j)) i) =
          output.outputWord factor width := by
  obtain ⟨power, resources, family, uniform, run⟩ :=
    shiftedEliminationBounds geometryDegree widthDegree
  refine ⟨2 * (widthDegree + geometryDegree * power) + 1, power, resources, family, uniform, ?_⟩
  intro n L input width hn blocks fits geometry coeffs
  obtain ⟨hdepth, hwidth, output, lengthEq, represents, hcount, hatoms, evaluate⟩ :=
    run n L input width blocks fits geometry coeffs
  have hsum := shifted_add_le_pow hn widthDegree (geometryDegree * power)
  have hD : 2 ^ ((n + 2) ^ (geometryDegree * power)) ≤
      2 ^ (n ^ (2 * (widthDegree + geometryDegree * power) + 1)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hH : L * 2 ^ ((n + 2) ^ widthDegree + (n + 2) ^ (geometryDegree * power)) ≤
      L * 2 ^ (n ^ (2 * (widthDegree + geometryDegree * power) + 1)) :=
    Nat.mul_le_mul_left L (Nat.pow_le_pow_right (by decide) hsum)
  refine ⟨hdepth, hwidth, output, lengthEq, represents, hcount.trans hD, fun atom h => ?_,
    evaluate⟩
  obtain ⟨degree, coefficient⟩ := hatoms atom h
  exact ⟨degree.trans hD, fun i => (coefficient i).trans hH⟩

end Sandwich
