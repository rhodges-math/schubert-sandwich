import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.PolynomialQuotient
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.MatrixWords

/-! # Route the exact triangular quotient equations into the integer determinant schedule -/

namespace RelativizedClasses

open Complexity Matrix Polynomial PolynomialSystems
open scoped Polynomial Matrix

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Read one shifted divisor coefficient, or the dividend coefficient in the replaced column. -/
def quotientMatrixEntryRoute (q pDegree rDegree slot row col bit : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let active := pDegree - rDegree + 1
  if row < active then
    if col < active then
      if col = slot then .copy ((rDegree + row) * n + bit)
      else if col ≤ rDegree + row then
        .copy (n * n + ((rDegree + row - col) * n + bit))
      else .constant false
    else .constant false
  else .constant (decide (row = col ∧ bit = 0))

/-- A quotient matrix uses the ordinary row-major frame of three fixed-width indices. -/
def quotientMatrixRoute (q pDegree rDegree slot wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let k := wire / n
  quotientMatrixEntryRoute q pDegree rDegree slot (k / n) (k % n) (wire % n)

/-- The top coefficient equations have fixed ambient dimension and one replacement column. -/
abbrev quotientDeterminantSchedule (q capacity pDegree rDegree slot : ℕ) : LayerSchedule :=
  (bitSource (2 * (2 ^ q * 2 ^ q))).routeInto
    (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q capacity) (quotientMatrixRoute q
      pDegree rDegree slot)

private noncomputable def integerQuotientArm {p r : ℤ[X]} (slot : ℕ) :
    Matrix (Fin (p.natDegree - r.natDegree + 1)) (Fin (p.natDegree - r.natDegree + 1)) ℤ :=
  let width := p.natDegree - r.natDegree + 1
  let A := symbolicSturmQuotientMatrix r r.natDegree width
  if h : slot < width then A.updateCol ⟨slot, h⟩ (fun i => p.coeff (r.natDegree + i.val))
  else A

private theorem integerQuotientArm_apply {p r : ℤ[X]} (slot : ℕ)
    (i j : Fin (p.natDegree - r.natDegree + 1)) :
    integerQuotientArm (p := p) (r := r) slot i j =
      if j.val = slot then p.coeff (r.natDegree + i.val)
      else if j.val ≤ r.natDegree + i.val then r.coeff (r.natDegree + i.val - j.val) else 0 := by
  unfold integerQuotientArm
  split
  · rw [Matrix.updateCol_apply]
    simp only [Fin.ext_iff, symbolicSturmQuotientMatrix, Matrix.of_apply]
  · rename_i hn
    have hne : j.val ≠ slot := fun e => hn (e ▸ j.isLt)
    simp only [ite_eq_right hne, symbolicSturmQuotientMatrix, Matrix.of_apply]

private theorem quotientMatrixEntry_read {q : ℕ} (p r : ℤ[X])
    (hp : p.natDegree + 1 ≤ 2 ^ q) (hr : r.natDegree ≤ p.natDegree) (slot : ℕ)
    (i j b : Fin (2 ^ q)) :
    let width := p.natDegree - r.natDegree + 1
    let h : width ≤ 2 ^ q := by omega
    (quotientMatrixEntryRoute q p.natDegree r.natDegree slot i.val j.val b.val).eval
      ((bitSource (2 * (2 ^ q * 2 ^ q))).contents (remainderPairBits p r) 0) =
      modularBit (integerMatrixWord h (integerQuotientArm (p := p) (r := r) slot) i j) b := by
  intro width h
  simp only [quotientMatrixEntryRoute, integerMatrixWord, Matrix.map_apply,
    PolynomialSystems.MatrixPadding.identityPad,
    Int.coe_castRingHom]
  by_cases hi : i.val < width
  · rw [ite_eq_left hi, dite_eq_left hi]
    by_cases hj : j.val < width
    · rw [ite_eq_left hj, dite_eq_left hj, integerQuotientArm_apply]
      by_cases h : j.val = slot
      · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval]
        let k : Fin (2 ^ q) := ⟨r.natDegree + i.val, by omega⟩
        simpa only [Bool.toNat_false, zero_mul, zero_add, Bool.false_eq_true, ite_false] using
          remainderFrameCoeff_read p r false k b
      · rw [ite_eq_right h, ite_eq_right h]
        by_cases ht : j.val ≤ r.natDegree + i.val
        · rw [ite_eq_left ht, ite_eq_left ht, AddressedGate.eval]
          let k : Fin (2 ^ q) := ⟨r.natDegree + i.val - j.val, by omega⟩
          simpa only [Bool.toNat_true, one_mul, ite_true] using remainderFrameCoeff_read p
            r true k b
        · simp [ht, AddressedGate.eval, modularBit]
    · rw [ite_eq_right hj, dite_eq_right hj, AddressedGate.eval]
      simp [modularBit]
  · rw [ite_eq_right hi, dite_eq_right hi, AddressedGate.eval]
    by_cases hj : j.val < width
    · have hne : i.val ≠ j.val := by omega
      simp [hj, hne, modularBit]
    · by_cases hEq : i.val = j.val
      · have hc : i = j := Fin.ext hEq
        simp [hj, hc, modularBit_one]
      · have hh : i ≠ j := fun e => hEq (congrArg Fin.val e)
        simp [hj, hEq, hh, modularBit]

private theorem quotientMatrixRoute_load {q : ℕ} (p r : ℤ[X])
    (hp : p.natDegree + 1 ≤ 2 ^ q) (hr : r.natDegree ≤ p.natDegree) (slot : ℕ) :
    let h : p.natDegree - r.natDegree + 1 ≤ 2 ^ q := by omega
    (fun w : Fin (matrixBitWidth q) =>
      (quotientMatrixRoute q p.natDegree r.natDegree slot w.val).eval
        ((bitSource (2 * (2 ^ q * 2 ^ q))).contents (remainderPairBits p r) 0)) =
      matrixWordBits (integerMatrixWord h (integerQuotientArm (p := p) (r := r) slot)) := by
  intro h
  funext w
  let n := 2 ^ q
  have hn : 0 < n := Nat.two_pow_pos q
  have ht : w.val / n < n * n := (Nat.div_lt_iff_lt_mul hn).mpr w.isLt
  let row : Fin n := ⟨w.val / n / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
  let col : Fin n := ⟨w.val / n % n, Nat.mod_lt _ hn⟩
  let bit : Fin n := ⟨w.val % n, Nat.mod_lt _ hn⟩
  exact quotientMatrixEntry_read p r hp hr slot row col bit

/-- Each arm emits the exact integer replacement determinant modulo the register width. -/
theorem quotientDeterminantSchedule_contents {q capacity : ℕ} (p r : ℤ[X])
    (hp : p.natDegree + 1 ≤ capacity) (hr : r.natDegree ≤ p.natDegree)
    (hw : capacity + 1 ≤ 2 ^ q) (slot : ℕ) (bit : Fin (2 ^ q)) :
    let S := quotientDeterminantSchedule q capacity p.natDegree r.natDegree slot
    S.contents (remainderPairBits p r) S.depth bit.val =
      modularBit ((integerQuotientArm (p := p) (r := r) slot).det : Word q) bit := by
  intro S
  let D := PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q capacity
  let input := remainderPairBits (q := q) p r
  let args := fun w : Fin (matrixBitWidth q) =>
    (quotientMatrixRoute q p.natDegree r.natDegree slot w.val).eval
      ((bitSource (2 * (2 ^ q * 2 ^ q))).contents input 0)
  rw [LayerSchedule.routeInto_contents]
  change D.contents args D.depth bit.val = _
  have load := quotientMatrixRoute_load p r (hp.trans ((Nat.le_succ _).trans hw)) hr slot
  change args = _ at load
  rw [load]
  exact integerDeterminantSchedule_contents (by omega) hw _ bit

/-- The quotient matrix lookup uses only indices and shifts from the two source prefixes. -/
theorem quotientDeterminantDirectory {q capacity pDegree rDegree slot : List Bool → ℕ}
    (hq : UnaryFn q) (hC : DirectoryNat capacity) (hp : DirectoryNat pDegree)
    (hr : DirectoryNat rDegree) (hs : DirectoryNat slot) :
    LayerDirectory (fun x => quotientDeterminantSchedule (q x) (capacity x) (pDegree x) (rDegree x)
      (slot x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  apply (LayerDirectory.source ((c 2).mul (n.mul n))).routeInto
    (PolynomialSystems.Berkowitz.berkowitzDeterminantDirectory hq hC)
  intro shape layer wire hf _ hh
  let w := n.comp hf
  let k := hh.div w
  let row := k.div w
  let col := k.mod w
  let bit := hh.mod w
  let a := ((hp.comp hf).sub (hr.comp hf)).add (c 1)
  let d := (hr.comp hf).add row
  let zero := DirectoryGate.constant false
  exact .branch (row.lt a)
    (.branch (col.lt a) (.branch (col.eq (hs.comp hf)) (.copy ((d.mul w).add bit))
      (.branch (col.le d) (.copy ((w.mul w).add (((d.sub col).mul w).add bit))) zero)) zero)
    (.test ((row.eq col).and (bit.eq (c 0))))


/-- An active replacement determinant is the exact coefficient numerator. -/
theorem quotientDeterminantSchedule_numerator {q capacity : ℕ} (p r : ℤ[X])
    (hp : p.natDegree + 1 ≤ capacity) (hr : r.natDegree ≤ p.natDegree) (hw : capacity + 1 ≤ 2 ^ q)
    (slot : Fin (p.natDegree - r.natDegree + 1)) (bit : Fin (2 ^ q)) :
    let S := quotientDeterminantSchedule q capacity p.natDegree r.natDegree slot.val
    S.contents (remainderPairBits p r) S.depth bit.val =
      modularBit ((symbolicSturmQuotient p r p.natDegree r.natDegree).coeff slot.val : Word
        q) bit := by
  intro S
  rw [quotientDeterminantSchedule_contents p r hp hr hw, integerQuotientArm,
    dite_eq_left slot.isLt, symbolicSturmQuotient_coeff, Matrix.cramer_apply]

end RelativizedClasses
