import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Integer.GridSamplePowers

/-! # Exact interpolation directly from a dense sample-word bank -/

namespace RelativizedClasses

open Complexity Matrix Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Read one coefficient or identity-padding bit in the Cramer bank. -/
def integerGridEntryRoute (q count slot row col bit : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let P := (powerBank q).width
  let E := (powerSchedule q 0 q).width
  if row < count then
    if col < count then
      if col = slot then .copy (n * P + (row * n + bit))
      else .copy (row * P + (col * E + bit))
    else .constant false
  else if col < count then .constant false
  else .constant (decide (row = col ∧ bit = 0))

/-- Decompose a packed matrix literal into its matrix, row, column and bit. -/
def integerGridInputRoute (q count wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let D := (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q count).width
  let k := wire % D
  let c := k / n
  if k < matrixBitWidth q then
    integerGridEntryRoute q count (wire / D) (c / n) (c % n) (k % n)
  else .constant false

/-- Replace each column in its own Vandermonde copy and divide the resulting determinants. -/
abbrev integerGridFromSamples (q count width : ℕ) : LayerSchedule :=
  (integerGridPowerFrame q).routeInto (integerGridCoefficientSchedule q count width)
    (integerGridInputRoute q count)

private theorem integerGridEntryRoute_correct {q count : ℕ} (hc : count + 1 ≤ 2 ^ q)
    (samples : Fin (2 ^ q) → ℤ) (slot : Fin (count + 1)) (row col bit : Fin (2 ^ q)) :
    let F := integerGridPowerFrame q
    (integerGridEntryRoute q count slot.val row.val col.val bit.val).eval
        (F.contents (integerGridSampleBits samples) F.depth) =
      modularBit (integerMatrixWord ((Nat.le_succ count).trans hc)
        (integerGridMatrix (fun i => samples (i.castLE ((Nat.le_succ count).trans hc))) slot)
          row col) bit := by
  intro F
  obtain ⟨hp, hs⟩ := integerGridPowerFrame_run samples
  simp only [integerGridEntryRoute, integerMatrixWord, Matrix.map_apply,
    PolynomialSystems.MatrixPadding.identityPad,
    Int.coe_castRingHom]
  by_cases hr : row.val < count
  · rw [ite_eq_left hr, dite_eq_left hr]
    by_cases hcol : col.val < count
    · rw [ite_eq_left hcol, dite_eq_left hcol]
      by_cases hslot : col.val = slot.val
      · rw [ite_eq_left hslot, AddressedGate.eval,
          integerGridMatrix, dite_eq_left (hslot ▸ hcol), Matrix.updateCol_apply,
          ite_eq_left (Fin.ext hslot)]
        exact hs row bit
      · rw [ite_eq_right hslot, AddressedGate.eval]
        have hentry : integerGridMatrix
            (fun i => samples (i.castLE ((Nat.le_succ count).trans hc))) slot
              ⟨row.val, hr⟩ ⟨col.val, hcol⟩ = (row.val : ℤ) ^ col.val := by
          by_cases h : slot.val < count
          · rw [integerGridMatrix, dite_eq_left h, Matrix.updateCol_apply]
            exact ite_eq_right (fun e => hslot (Fin.ext_iff.mp e))
          · rw [integerGridMatrix, dite_eq_right h]
            rfl
        rw [hentry, Int.cast_pow, Int.cast_natCast]
        exact hp row col bit
    · simp [hcol, AddressedGate.eval, modularBit]
  · rw [ite_eq_right hr, dite_eq_right hr]
    by_cases hcol : col.val < count
    · simp [hcol, AddressedGate.eval, modularBit]
    · rw [ite_eq_right hcol, ite_eq_right hcol, AddressedGate.eval]
      by_cases e : row = col
      · rw [ite_eq_left e, Int.cast_one, modularBit_one, e]
        simp
      · rw [ite_eq_right e]
        have en : row.val ≠ col.val := fun h => e (Fin.ext h)
        simp [en, modularBit]

private theorem integerGridInputRoute_pack {q count : ℕ} (hc : count + 1 ≤ 2 ^ q)
    (samples : Fin (2 ^ q) → ℤ) :
    let F := integerGridPowerFrame q
    (fun wire : Fin (integerGridDeterminants q count).literalCount =>
      (integerGridInputRoute q count wire.val).eval (F.contents (integerGridSampleBits samples)
        F.depth)) =
      integerGridInputs hc (fun i => samples (i.castLE ((Nat.le_succ count).trans hc))) := by
  intro F
  funext wire
  obtain ⟨slot, k, hw⟩ := exists_block_address wire
  simp only [integerGridInputRoute, hw, block_address_div slot k, block_address_mod slot k,
    integerGridInputs, LayerSchedule.packBlocks]
  change (if k.val < matrixBitWidth q then integerGridEntryRoute q count slot.val
      (k.val / (2 ^ q) / (2 ^ q)) (k.val / (2 ^ q) % (2 ^ q)) (k.val % (2 ^ q))
    else AddressedGate.constant false).eval (F.contents (integerGridSampleBits samples) F.depth) =
      if hk : k.val < matrixBitWidth q then
        matrixWordBits (integerMatrixWord ((Nat.le_succ count).trans hc)
          (integerGridMatrix (fun i => samples (i.castLE ((Nat.le_succ count).trans hc)))
            slot)) ⟨k.val, hk⟩
      else false
  by_cases hk : k.val < matrixBitWidth q
  · rw [ite_eq_left hk, dite_eq_left hk]
    let m : Fin (matrixBitWidth q) := ⟨k.val, hk⟩
    let n := 2 ^ q
    have hcell : m.val / n < n * n := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr m.isLt
    let row : Fin n := ⟨m.val / n / n, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr hcell⟩
    let col : Fin n := ⟨m.val / n % n, Nat.mod_lt _ (Nat.two_pow_pos q)⟩
    let bit : Fin n := ⟨m.val % n, Nat.mod_lt _ (Nat.two_pow_pos q)⟩
    exact integerGridEntryRoute_correct hc samples slot row col bit
  · rw [ite_eq_right hk, dite_eq_right hk, AddressedGate.eval]

/-- The input word at row i is the exact sample p(i); each result is one exact coefficient word. -/
theorem integerGridFromSamples_contents {q count width : ℕ}
    (hc : count + 1 ≤ 2 ^ q) (hw : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (p : ℤ[X]) (hp : p.natDegree < count)
    (hden : (integerGridVandermonde count).det.natAbs ≤ 2 ^ width)
    (hn : ∀ slot, |((integerGridVandermonde count).cramer (fun i => p.eval (i.val : ℤ)) slot : ℝ)| ≤
      (2 : ℝ) ^ width) (slot : Fin count) (bit : Fin (2 ^ q)) :
    (integerGridFromSamples q count width).contents
      (integerGridSampleBits (fun i => p.eval (i.val : ℤ))) (integerGridFromSamples q count
        width).depth
      (slot.val * (parallelDivisionSchedule q width).width + bit.val) =
      modularBit (p.coeff slot.val : Word q) bit := by
  rw [LayerSchedule.routeInto_contents, integerGridInputRoute_pack hc]
  exact integerGridCoefficientSchedule_bit hc hw p hp hden hn slot bit

/-- The same compact directory handles any given integer sample words. -/
theorem integerGridFromSamplesDirectory {q count width : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hw : DirectoryNat width) :
    LayerDirectory (fun x => integerGridFromSamples (q x) (count x) (width x)) := by
  let D := PolynomialSystems.Berkowitz.berkowitzDeterminantDirectory hq hc
  let P := powerBankDirectory hq
  let E := modularPowerDirectory hq (DirectoryNat.constant 0) (DirectoryNat.ofUnary hq)
  let W := DirectoryNat.twoPow hq
  apply (integerGridPowerDirectory hq).routeInto (integerGridCoefficientDirectory hq hc hw)
  intro shape layer wire hs _ hi
  let n := W.comp hs
  let c := hc.comp hs
  let dw := D.width.comp hs
  let pw := P.width.comp hs
  let ew := E.width.comp hs
  let localBit := hi.mod dw
  let a := localBit.div n
  let slot := hi.div dw
  let row := a.div n
  let col := a.mod n
  let bit := localBit.mod n
  let z := DirectoryGate.constant false
  exact .branch (localBit.lt ((n.mul n).mul n))
    (.branch (row.lt c)
      (.branch (col.lt c)
        (.branch (col.eq slot)
          (.copy ((n.mul pw).add ((row.mul n).add bit)))
          (.copy ((row.mul pw).add ((col.mul ew).add bit)))) z)
      (.branch (col.lt c) z (.test ((row.eq col).and (bit.eq (DirectoryNat.constant 0)))))) z

end RelativizedClasses
