import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.RemainderFrame
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Directory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPolynomialEval
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.PackedTwoRecords

/-! # Word-addressed coefficient systems for monic polynomial remainders -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems Matrix
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The two integer coefficient arrays are kept as adjacent polynomial prefixes. -/
noncomputable def remainderPairBits {q : ℕ} (p r : ℤ[X]) : Fin (2 * (2 ^ q * 2 ^ q)) → Bool :=
  carryInputs (polynomialPrefixBits (p.map (Int.castRingHom (Word q))))
    (polynomialPrefixBits (r.map (Int.castRingHom (Word q))))

/-- A Cramer slot below the active dimension replaces one column. The last slot retains the
denominator. -/
def remainderCramerWordMatrix (p r : ℤ[X]) (degree active slot capacity : ℕ) :
    Matrix (Fin capacity) (Fin capacity) ℤ :=
  fun row col => if slot < active ∧ col.val = slot then
    if row.val = 0 then 1 else 0
  else integerRemainderFrame p r degree capacity row col

/-- Read a shifted coefficient or a designated identity or right-hand-side literal. -/
def remainderFrameEntryRoute (q pDegree rDegree degree slot row col bit : ℕ) : AddressedGate :=
  let width := 2 ^ q
  let rCount := rDegree - degree
  let active := rCount + (pDegree - degree)
  if slot < active ∧ col = slot then .constant (decide (row = 0 ∧ bit = 0))
  else if row < active then
    if col < active then
      if col < rCount then
        if col ≤ degree + row then .copy ((degree + row - col) * width + bit) else .constant false
      else
        let k := col - rCount
        if k ≤ degree + row then .copy (width * width + ((degree + row - k) * width + bit))
        else .constant false
    else .constant false
  else if col < active then .constant false
  else .constant (decide (row = col ∧ bit = 0))

/-- Matrix words are addressed by fixed row, column, and word-bit fields. -/
def remainderFrameRoute (q pDegree rDegree degree slot wire : ℕ) : AddressedGate :=
  let width := 2 ^ q
  let entry := wire / width
  remainderFrameEntryRoute q pDegree rDegree degree slot (entry / width) (entry % width)
    (wire % width)

/-- One fixed-size determinant arm covers both ordinary and replaced-column coefficient matrices. -/
abbrev remainderDeterminantSchedule (q size pDegree rDegree degree slot : ℕ) : LayerSchedule :=
  (bitSource (2 * (2 ^ q * 2 ^ q))).routeInto
    (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q size)
    (remainderFrameRoute q pDegree rDegree degree slot)

/-- Read one coefficient word from the first or second source prefix. -/
theorem remainderFrameCoeff_read {q : ℕ} (p r : ℤ[X]) (second : Bool)
    (j bit : Fin (2 ^ q)) :
    (bitSource (2 * (2 ^ q * 2 ^ q))).contents (remainderPairBits p r) 0
      (second.toNat * (2 ^ q * 2 ^ q) + (j.val * 2 ^ q + bit.val)) =
      modularBit (((if second then r else p).coeff j.val : ℤ) : Word q) bit := by
  let k := polynomialPrefixAddress j bit
  let left := polynomialPrefixBits (p.map (Int.castRingHom (Word q)))
  let right := polynomialPrefixBits (r.map (Int.castRingHom (Word q)))
  cases second
  · have h := bitSource_carryInputs_first left right k
    have hc := polynomialPrefixBits_at (p.map (Int.castRingHom (Word q))) j bit
    simpa only [Bool.toNat_false, zero_mul, zero_add, Bool.false_eq_true, ite_false, coeff_map,
      Int.coe_castRingHom, remainderPairBits, k, polynomialPrefixAddress, left, right]
        using h.trans hc
  · have h := bitSource_carryInputs_second left right k
    have hc := polynomialPrefixBits_at (r.map (Int.castRingHom (Word q))) j bit
    simpa only [Bool.toNat_true, one_mul, ite_true, coeff_map, Int.coe_castRingHom,
      remainderPairBits, k, polynomialPrefixAddress, left, right] using h.trans hc

private theorem remainderFrameEntry_correct {q size : ℕ} (hsize : size ≤ 2 ^ q)
    (p r : ℤ[X]) (degree slot : ℕ)
    (ha : r.natDegree + p.natDegree ≤ size)
    (hj : degree ≤ p.natDegree) (hk : degree ≤ r.natDegree)
    (row col bit : Fin (2 ^ q)) :
    let width := 2 ^ q
    let active := (r.natDegree - degree) + (p.natDegree - degree)
    (remainderFrameEntryRoute q p.natDegree r.natDegree degree slot row.val col.val bit.val).eval
      ((bitSource (2 * (width * width))).contents (remainderPairBits p r) 0) =
      modularBit ((remainderCramerWordMatrix p r degree active slot width row col : ℤ) : Word
        q) bit := by
  intro width active
  simp only [remainderFrameEntryRoute, remainderCramerWordMatrix]
  by_cases hcol : slot < active ∧ col.val = slot
  · rw [ite_eq_left hcol, ite_eq_left hcol, AddressedGate.eval]
    by_cases hrow : row.val = 0
    · simp only [hrow, true_and, ite_true, Int.cast_one, modularBit_one]
    · simp [hrow, modularBit]
  · rw [ite_eq_right hcol, ite_eq_right hcol]
    unfold integerRemainderFrame integerRemainderEntry
    by_cases hrow : row.val < active
    · rw [ite_eq_left hrow, ite_eq_left hrow]
      by_cases hs : col.val < (r.natDegree - degree) + (p.natDegree - degree)
      · rw [ite_eq_left hs, ite_eq_left hs]
        by_cases hr : col.val < r.natDegree - degree
        · rw [ite_eq_left hr, ite_eq_left hr]
          by_cases ht : col.val ≤ degree + row.val
          · rw [ite_eq_left ht, ite_eq_left ht, AddressedGate.eval]
            have hm : degree + row.val < r.natDegree + p.natDegree := by
              change row.val < (r.natDegree - degree) + (p.natDegree - degree) at hrow
              omega
            have hf : degree + row.val - col.val < width :=
              (Nat.sub_le _ _).trans_lt (hm.trans_le (ha.trans hsize))
            simpa only [Bool.toNat_false, zero_mul, zero_add, Bool.false_eq_true, ite_false] using
              remainderFrameCoeff_read p r false ⟨_, hf⟩ bit
          · simp [ht, AddressedGate.eval, modularBit]
        · rw [ite_eq_right hr, ite_eq_right hr]
          let k := col.val - (r.natDegree - degree)
          by_cases ht : k ≤ degree + row.val
          · change (if k ≤ degree + row.val then AddressedGate.copy _ else .constant false).eval _ =
              modularBit (↑(if k ≤ degree + row.val then r.coeff (degree + row.val - k) else
                0) : Word q) bit
            rw [ite_eq_left ht, ite_eq_left ht, AddressedGate.eval]
            have hm : degree + row.val < r.natDegree + p.natDegree := by
              change row.val < (r.natDegree - degree) + (p.natDegree - degree) at hrow
              omega
            have hf : degree + row.val - k < width :=
              (Nat.sub_le _ _).trans_lt (hm.trans_le (ha.trans hsize))
            simpa only [Bool.toNat_true, one_mul, ite_true] using
              remainderFrameCoeff_read p r true ⟨_, hf⟩ bit
          · simp [k, ht, AddressedGate.eval, modularBit]
      · simp [hs, AddressedGate.eval, modularBit]
    · rw [ite_eq_right hrow, ite_eq_right hrow]
      by_cases hs : col.val < (r.natDegree - degree) + (p.natDegree - degree)
      · simp [hs, AddressedGate.eval, modularBit]
      · rw [ite_eq_right hs, ite_eq_right hs, AddressedGate.eval]
        by_cases he : row.val = col.val
        · simp [he, modularBit_one]
        · simp [he, modularBit]

/-- The fixed-width determinant arm computes the ordinary or replaced-column determinant. -/
theorem remainderDeterminantSchedule_contents {q size : ℕ} (hsize : size + 1 ≤ 2 ^ q)
    (p r : ℤ[X]) (degree slot : ℕ) (ha : r.natDegree + p.natDegree ≤ size)
    (hj : degree ≤ p.natDegree) (hk : degree ≤ r.natDegree) (bit : Fin (2 ^ q)) :
    let active := (r.natDegree - degree) + (p.natDegree - degree)
    let S := remainderDeterminantSchedule q size p.natDegree r.natDegree degree slot
    S.contents (remainderPairBits p r) S.depth bit.val =
      modularBit ((remainderCramerWordMatrix p r degree active slot size).det : Word q) bit := by
  intro active S
  let F := bitSource (2 * (2 ^ q * 2 ^ q))
  let D := PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q size
  let A := (remainderCramerWordMatrix p r degree active slot (2 ^ q)).map (Int.castRingHom (Word q))
  let route := remainderFrameRoute q p.natDegree r.natDegree degree slot
  have hpack : (fun i : Fin D.literalCount => (route i.val).eval (F.contents (remainderPairBits
    p r) 0)) =
      matrixWordBits A := by
    funext i
    have hi : i.val / 2 ^ q < 2 ^ q * 2 ^ q :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).mpr i.isLt
    let row : Fin (2 ^ q) := ⟨i.val / 2 ^ q / 2 ^ q, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos
      q)).mpr hi⟩
    let col : Fin (2 ^ q) := ⟨i.val / 2 ^ q % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos q)⟩
    let b : Fin (2 ^ q) := ⟨i.val % 2 ^ q, Nat.mod_lt _ (Nat.two_pow_pos q)⟩
    exact remainderFrameEntry_correct ((Nat.le_succ size).trans hsize) p r degree slot ha
      hj hk row col b
  change (F.routeInto D route).contents (remainderPairBits p r) (F.routeInto D route).depth
    bit.val = _
  rw [LayerSchedule.routeInto_contents, hpack,
    PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule_contents A hsize]
  have hA : PolynomialSystems.Berkowitz.restrictMatrixWord A ((Nat.le_succ size).trans hsize) =
      (remainderCramerWordMatrix p r degree active slot size).map (Int.castRingHom (Word q)) :=
    Matrix.ext fun _ _ => rfl
  rw [hA]
  change modularBit ((Int.castRingHom (Word q)).mapMatrix
    (remainderCramerWordMatrix p r degree active slot size)).det bit = _
  rw [← RingHom.map_det]
  rfl

/-- These coefficient-system gates have compact arithmetic addresses. -/
theorem remainderDeterminantDirectory {q size pDegree rDegree degree slot : List Bool → ℕ}
    (hq : UnaryFn q) (hsz : DirectoryNat size) (hp : DirectoryNat pDegree) (hr : DirectoryNat
      rDegree)
    (hd : DirectoryNat degree) (hs : DirectoryNat slot) :
    LayerDirectory (fun x => remainderDeterminantSchedule (q x) (size x) (pDegree x) (rDegree x)
      (degree x) (slot x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  apply (LayerDirectory.source ((c 2).mul (n.mul n))).routeInto
    (PolynomialSystems.Berkowitz.berkowitzDeterminantDirectory hq hsz)
  intro shape layer wire hshape _ hw
  let w := n.comp hshape
  let d := hd.comp hshape
  let s := hs.comp hshape
  let m := (hr.comp hshape).sub d
  let A := m.add ((hp.comp hshape).sub d)
  let i := (hw.div w).div w
  let j := (hw.div w).mod w
  let b := hw.mod w
  let k := j.sub m
  let h := d.add i
  let z := DirectoryGate.constant false
  exact .branch ((s.lt A).and (j.eq s)) (.test ((i.eq (c 0)).and (b.eq (c 0))))
    (.branch (i.lt A)
      (.branch (j.lt A) (.branch (j.lt m)
        (.branch (j.le h) (.copy (((h.sub j).mul w).add b)) z)
        (.branch (k.le h) (.copy ((w.mul w).add (((h.sub k).mul w).add b))) z)) z)
      (.branch (j.lt A) z (.test ((i.eq j).and (b.eq (c 0))))))

end RelativizedClasses
