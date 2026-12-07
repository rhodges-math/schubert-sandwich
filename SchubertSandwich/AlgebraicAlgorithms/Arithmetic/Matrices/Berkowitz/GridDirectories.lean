import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.ColumnDirectories

/-! # Compact directories for the moment and negated-column banks -/

namespace PolynomialSystems.Berkowitz

open Complexity RelativizedClasses

private theorem momentGridRouter {q n : List Bool → ℕ} (hq : UnaryFn q) (hn : DirectoryNat n) :
    DirectoryRouter (fun x _ wire => momentGridRoute (q x) (n x) wire) := by
  intro shape layer wire hf _ hw
  let q' := hq.comp hf
  let n' := hn.comp hf
  let N := DirectoryNat.twoPow q'
  let P := (flatMatrixProductDirectory hq).width.comp hf
  let V := (matrixProductBankDirectory hq (hq.add (UnaryFn.const 1))).width.comp hf
  let cell := hw.div V
  let localWire := hw.mod V
  let row := cell.div N
  let k := cell.mod N
  let factor := localWire.div P
  let bit := localWire.mod P
  exact .branch (row.lt n')
    (matrixOperandGate_directory q' bit
      (fun x => momentFactorBitGate (q (shape x)) (n (shape x)) ((wire x / (momentGridBank (q
        (shape x))).width) / 2 ^ q (shape x))
        (wire x / (momentGridBank (q (shape x))).width % 2 ^ q (shape x))
        (wire x % (momentGridBank (q (shape x))).width / (flatMatrixProduct (q (shape x))).width))
      (fun hi hj hb => momentFactorBitGate_directory q' n' row k factor hi hj hb))
    (DirectoryGate.constant false)

/-- Compute the full moment grid directory from the word exponent and active matrix dimension. -/
theorem momentGridDirectory {q n : List Bool → ℕ} (hq : UnaryFn q) (hn : DirectoryNat n) :
    LayerDirectory (fun x => berkowitzMomentGrid (q x) (n x)) := by
  let N := DirectoryNat.twoPow hq
  let W := (N.mul N).mul N
  let bank := (matrixProductBankDirectory hq (hq.add (UnaryFn.const 1))).replicate (N.mul N)
  apply (LayerDirectory.source W).routeInto (bank.carryAlong W)
  intro shape layer wire hf hl hw
  let core := bank.width.comp hf
  let lit := bank.literalCount.comp hf
  exact .branch (hw.lt core) (.branch (hw.lt lit) (momentGridRouter hq hn hf hl hw)
    (DirectoryGate.constant false)) (.copy (hw.sub core))

private theorem columnGridRouter {q n : List Bool → ℕ} (hq : UnaryFn q) (hn : DirectoryNat n) :
    DirectoryRouter (fun x _ wire => columnGridRoute (q x) (n x) wire) := by
  intro shape layer wire hf _ hw
  let q' := hq.comp hf
  let n' := hn.comp hf
  let N := DirectoryNat.twoPow q'
  let W := (wordSubtractDirectory hq).width.comp hf
  let cell := hw.div W
  let row := cell.div N
  let j := hw.mod W
  let e := cell.mod N
  let b := j.sub N
  let rIndex (x : List Bool) : Fin (2 ^ q (shape x)) :=
    ⟨wire x / (wordSubtractSchedule (q (shape x))).width / 2 ^ q (shape x) % 2 ^ q (shape x),
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let eIndex (x : List Bool) : Fin (2 ^ q (shape x)) :=
    ⟨wire x / (wordSubtractSchedule (q (shape x))).width % 2 ^ q (shape x),
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let bIndex (x : List Bool) : Fin (2 ^ q (shape x)) :=
    ⟨(wire x % (wordSubtractSchedule (q (shape x))).width - 2 ^ q (shape x)) % 2 ^ q (shape x),
      Nat.mod_lt _ (Nat.two_pow_pos _)⟩
  let gate := unsignedColumnGate_directory q' n' (r := rIndex) (e := eIndex) (b := bIndex)
    (row.mod N) e (b.mod N)
  have h := DirectoryGate.branch (row.lt N)
    (.branch ((N.le j).and (j.lt ((DirectoryNat.constant 2).mul N))) gate (DirectoryGate.constant
      false))
    (DirectoryGate.constant false)
  refine h.equal fun x => ?_
  let Q := q (shape x)
  let M := 2 ^ Q
  let C := wire x / (wordSubtractSchedule Q).width
  let J := wire x % (wordSubtractSchedule Q).width
  change (if C / M < M then
      if M ≤ J ∧ J < 2 * M then unsignedColumnGate Q (n (shape x)) (rIndex x) (eIndex x) (bIndex x)
      else .constant false
    else .constant false) =
    (if hr : C / M < M then
      if hb : M ≤ J ∧ J < 2 * M then
        unsignedColumnGate Q (n (shape x)) ⟨C / M, hr⟩ ⟨C % M, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
          ⟨J - M, by omega⟩
      else .constant false
    else .constant false)
  by_cases hr : C / M < M
  · rw [ite_eq_left hr, dite_eq_left hr]
    by_cases hj : M ≤ J ∧ J < 2 * M
    · have hb : J - M < M := by omega
      have hRow : rIndex x = ⟨C / M, hr⟩ := Fin.ext (Nat.mod_eq_of_lt hr)
      have hBit : bIndex x = ⟨J - M, hb⟩ := Fin.ext (Nat.mod_eq_of_lt hb)
      rw [ite_eq_left hj, dite_eq_left hj, hRow, hBit]
    · rw [ite_eq_right hj, dite_eq_right hj]
  · rw [ite_eq_right hr, dite_eq_right hr]

/-- Compute the full signed column grid directory from the word exponent and active matrix
dimension. -/
theorem columnGridDirectory {q n : List Bool → ℕ} (hq : UnaryFn q) (hn : DirectoryNat n) :
    LayerDirectory (fun x => berkowitzColumnGrid (q x) (n x)) :=
  let N := DirectoryNat.twoPow hq
  (momentGridDirectory hq hn).routeInto ((wordSubtractDirectory hq).replicate (N.mul N))
    (columnGridRouter hq hn)

end PolynomialSystems.Berkowitz
