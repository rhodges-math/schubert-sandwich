import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.DeterminantCircuit
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.GridInterpolation
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ParallelDivisionSize

/-! # Recover the interpolation coefficients from the exact determinant words -/

namespace RelativizedClasses

open Matrix Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The last matrix is the denominator; the preceding matrices replace one column each. -/
def integerGridMatrix {count : ℕ} (samples : Fin count → ℤ) (slot : Fin (count + 1)) :
    Matrix (Fin count) (Fin count) ℤ :=
  if h : slot.val < count then
    (integerGridVandermonde count).updateCol ⟨slot.val, h⟩ samples
  else integerGridVandermonde count

/-- Read all Cramer determinants and the denominator in parallel. -/
abbrev integerGridDeterminants (q count : ℕ) : LayerSchedule :=
  (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q count).replicate (count + 1)

/-- Pack all the matrices in the determinant-bank layout. -/
def integerGridInputs {q count : ℕ} (h : count + 1 ≤ 2 ^ q) (samples : Fin count → ℤ) :
    Fin (integerGridDeterminants q count).literalCount → Bool :=
  (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q count).packBlocks (fun slot =>
    matrixWordBits (integerMatrixWord ((Nat.le_succ count).trans h) (integerGridMatrix
      samples slot)))

/-- The ith divider reads one Cramer dividend and the final determinant as divisor. -/
def integerGridDivisionRoute (q count width wire : ℕ) : AddressedGate :=
  let W := (parallelDivisionSchedule q width).width
  let D := (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q count).width
  let slot := wire / W
  let bit := wire % W
  if bit < 2 ^ q then .copy (slot * D + bit)
  else if bit < 2 * 2 ^ q then .copy (count * D + (bit - 2 ^ q))
  else .constant false

/-- Exact integer division produces the low word in each coefficient block. -/
abbrev integerGridCoefficientSchedule (q count width : ℕ) : LayerSchedule :=
  (integerGridDeterminants q count).routeInto ((parallelDivisionSchedule q width).replicate count)
    (integerGridDivisionRoute q count width)

private theorem integerGridDeterminants_bit {q count : ℕ} (h : count + 1 ≤ 2 ^ q)
    (samples : Fin count → ℤ) (slot : Fin (count + 1)) (bit : Fin (2 ^ q)) :
    (integerGridDeterminants q count).contents (integerGridInputs h samples)
      (integerGridDeterminants q count).depth
      (slot.val * (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q count).width
        + bit.val) =
      modularBit ((integerGridMatrix samples slot).det : Word q) bit := by
  let D := PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q count
  have hD : 2 ^ q ≤ D.resultCount := by
    change 2 ^ q ≤ (if Even count then bitSource (2 ^ q) else wordSubtractSchedule q).resultCount
    split <;> rfl
  let j : Fin D.width := ⟨bit.val, bit.isLt.trans_le (hD.trans D.resultCount_le)⟩
  change (D.replicate _).contents (integerGridInputs h samples) D.depth (slot.val * D.width
    + j.val) = _
  let args := fun slot : Fin (count + 1) =>
    (show Fin D.literalCount → Bool from
      matrixWordBits (integerMatrixWord ((Nat.le_succ count).trans h) (integerGridMatrix
        samples slot)))
  change (D.replicate (count + 1)).contents (D.packBlocks args) D.depth (slot.val * D.width
    + j.val) = _
  rw [D.replicate_contents args D.depth slot j]
  exact integerDeterminantSchedule_contents le_rfl h _ bit

private theorem integerGridDivisionRoute_eval {q count width : ℕ} (h : count + 1 ≤ 2 ^ q)
    (samples : Fin count → ℤ) (slot : Fin count) (bit : Fin (parallelDivisionSchedule q
      width).width) :
    let numerator := (integerGridVandermonde count).cramer samples slot
    let denominator := (integerGridVandermonde count).det
    (integerGridDivisionRoute q count width
      (slot.val * (parallelDivisionSchedule q width).width + bit.val)).eval
      ((integerGridDeterminants q count).contents (integerGridInputs h samples)
        (integerGridDeterminants q count).depth) =
      if hb : bit.val < 2 * 2 ^ q then
        carryInputs (modularBit (numerator : Word q)) (modularBit (denominator : Word q)) ⟨bit.val,
          hb⟩
      else false := by
  intro numerator denominator
  simp only [integerGridDivisionRoute, block_address_div slot bit, block_address_mod slot bit]
  by_cases h' : bit.val < 2 ^ q
  · have hb : bit.val < 2 * 2 ^ q := by omega
    rw [ite_eq_left h', dite_eq_left hb, AddressedGate.eval, carryInputs, dite_eq_left h']
    change _ = modularBit ((integerGridVandermonde count).cramer samples slot : Word q) ⟨bit.val,
      h'⟩
    rw [Matrix.cramer_apply]
    have a := integerGridDeterminants_bit h samples (slot.castSucc) ⟨bit.val, h'⟩
    simpa only [integerGridMatrix, Fin.val_castSucc, dite_eq_left slot.isLt] using a
  · rw [ite_eq_right h']
    by_cases hb : bit.val < 2 * 2 ^ q
    · rw [ite_eq_left hb, dite_eq_left hb, AddressedGate.eval, carryInputs, dite_eq_right h']
      have a := integerGridDeterminants_bit h samples (Fin.last count) ⟨bit.val - 2 ^ q, by omega⟩
      simpa only [integerGridMatrix, Fin.val_last, dite_eq_right (Nat.lt_irrefl _)] using a
    · rw [ite_eq_right hb, dite_eq_right hb, AddressedGate.eval]

private theorem integerGridDivisionRoute_pack {q count width : ℕ} (h : count + 1 ≤ 2 ^ q)
    (samples : Fin count → ℤ) :
    let S := parallelDivisionSchedule q width
    (fun wire : Fin (S.replicate count).literalCount =>
      (integerGridDivisionRoute q count width wire.val).eval
        ((integerGridDeterminants q count).contents (integerGridInputs h samples)
          (integerGridDeterminants q count).depth)) =
    S.packBlocks (fun slot => carryInputs
      (modularBit ((integerGridVandermonde count).cramer samples slot : Word q))
      (modularBit ((integerGridVandermonde count).det : Word q))) := by
  intro S
  funext wire
  obtain ⟨slot, bit, hw⟩ := exists_block_address wire
  simp only [LayerSchedule.packBlocks, hw, block_address_div slot bit, block_address_mod slot bit]
  exact integerGridDivisionRoute_eval h samples slot bit

/-- The circuit returns each exact coefficient modulo the word base whenever
the determinant words fit the signed divider. -/
theorem integerGridCoefficientSchedule_bit {q count width : ℕ}
    (h : count + 1 ≤ 2 ^ q) (hwidth : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (p : ℤ[X]) (hp : p.natDegree < count)
    (hden : (integerGridVandermonde count).det.natAbs ≤ 2 ^ width)
    (hn : ∀ slot, |((integerGridVandermonde count).cramer (fun i => p.eval (i.val : ℤ)) slot : ℝ)| ≤
      (2 : ℝ) ^ width)
    (slot : Fin count) (bit : Fin (2 ^ q)) :
    (integerGridCoefficientSchedule q count width).contents
      (integerGridInputs h (fun i => p.eval (i.val : ℤ))) (integerGridCoefficientSchedule q
        count width).depth
      (slot.val * (parallelDivisionSchedule q width).width + bit.val) =
      modularBit (p.coeff slot.val : Word q) bit := by
  let S := parallelDivisionSchedule q width
  let j := bit.castLE S.resultCount_le
  let samples := fun i : Fin count => p.eval (i.val : ℤ)
  rw [LayerSchedule.routeInto_contents, integerGridDivisionRoute_pack h samples]
  change (S.replicate count).contents _ S.depth (slot.val * S.width + j.val) = _
  let args := fun slot : Fin count =>
    carryInputs (modularBit ((integerGridVandermonde count).cramer samples slot : Word q))
      (modularBit ((integerGridVandermonde count).det : Word q))
  change (S.replicate count).contents (S.packBlocks args) S.depth (slot.val * S.width + j.val) = _
  rw [S.replicate_contents args S.depth slot j]
  change S.contents _ S.depth bit.val = _
  have run := parallelDivisionSchedule_eval hwidth _ _
    (integerGridVandermonde_det_pos count) hden (hn slot) bit
  rw [integerGridVandermonde_coeff p hp] at run
  exact (S.eval_eq_contents (args slot) (show Fin S.resultCount from bit)).symm.trans run

end RelativizedClasses
