import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.MatrixWords
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.WordBounds
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.DeterminantCircuit
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.Directory

/-! # Addressed determinants for the Newton equations -/

namespace PolynomialSystems

open Matrix

/-- One register selector addresses the common determinant or a Cramer numerator. -/
def newtonIntegerArm {degree : ℕ} (a : Fin (degree + 1) → GaussianFraction) (slot : ℕ) :
    Matrix (Fin ((degree + 1) * 2)) (Fin ((degree + 1) * 2)) ℤ :=
  if h : slot < (degree + 1) * 2 then
    (newtonIntegerMatrix a).updateCol ⟨slot, h⟩ (newtonIntegerRightSide a)
  else newtonIntegerMatrix a

/-- The active square differs from the Newton matrix only in the chosen column. -/
theorem newtonIntegerArm_apply {degree : ℕ} (a : Fin (degree + 1) → GaussianFraction) (slot : ℕ)
    (row col : Fin ((degree + 1) * 2)) :
    newtonIntegerArm a slot row col =
      if col.val = slot then newtonIntegerRightSide a row else newtonIntegerMatrix a row col := by
  unfold newtonIntegerArm
  split
  · simp only [Matrix.updateCol_apply, Fin.ext_iff]
  · rename_i h
    have hne : col.val ≠ slot := by have hc := col.isLt; omega
    rw [ite_eq_right hne]

/-- Each active replacement column gives a Cramer numerator. -/
theorem newtonIntegerArm_det {degree : ℕ} (a : Fin (degree + 1) → GaussianFraction)
    (slot : Fin ((degree + 1) * 2)) :
    (newtonIntegerArm a slot.val).det = (newtonIntegerMatrix a).cramer (newtonIntegerRightSide
      a) slot := by
  rw [newtonIntegerArm, dite_eq_left slot.isLt, Matrix.cramer_apply]

end PolynomialSystems

namespace RelativizedClasses

open Complexity Matrix PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The diagonal uses its scaled word. The remaining lower coordinates use the
moment with the sign selected from the two row parities. -/
def newtonMatrixEntryRoute (q degree slot row col bit : ℕ) : AddressedGate :=
  let d := degree + 1
  let stride := (wordSumSchedule q).width
  let r := row / 2
  let c := col / 2
  let ri := row % 2
  let ci := col % 2
  if row < 2 * d then
    if col < 2 * d then
      if col = slot then
        if row = 0 then .copy (5 * d * stride + bit) else .constant false
      else if r = c then
        if ri = ci then .copy (r * stride + bit) else .constant false
      else if c < r then
        let im := decide (ri ≠ ci)
        let s := decide (ri = 0 ∧ ri ≠ ci)
        let neg := if (r + c) % 2 = 0 then s else !s
        .copy (newtonSignedWordIndex degree neg im (r - c) * stride + bit)
      else .constant false
    else .constant false
  else .constant (decide (row = col ∧ bit = 0))

/-- A determinant input is indexed by its row, column, and bit in the padded square. -/
def newtonMatrixRoute (q degree slot wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  let k := wire / n
  newtonMatrixEntryRoute q degree slot (k / n) (k % n) (wire % n)

/-- Append the determinant to the checked packed Newton matrix frame. -/
abbrev newtonDeterminantSchedule (q degree slot : ℕ) : LayerSchedule :=
  (newtonMatrixWordSchedule q degree).routeInto
    (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q ((degree + 1) * 2))
      (newtonMatrixRoute q degree slot)

private theorem newtonConditionalBit {A : Type*} (p r : Prop) [Decidable p] [Decidable r]
    (x y : A) :
    (if (if p then decide r else !decide r) then x else y) =
      if p then (if r then x else y) else (if r then y else x) := by
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
    by_cases hr : r
    · rw [decide_eq_true hr, ite_eq_left hr]
      all_goals rfl
    · rw [decide_eq_false hr, ite_eq_right hr]
      all_goals rfl
  · rw [ite_eq_right hp, ite_eq_right hp]
    by_cases hr : r
    · rw [decide_eq_true hr, ite_eq_left hr]
      all_goals rfl
    · rw [decide_eq_false hr, ite_eq_right hr]
      all_goals rfl

private theorem newtonMatrixSignedEntry {degree : ℕ} (a : Fin (degree + 1) → GaussianFraction)
    (row col : Fin (degree + 1)) (r c : Fin 2) (h : col < row) :
    let im := decide (r.val ≠ c.val)
    let s := decide (r.val = 0 ∧ r.val ≠ c.val)
    let neg := if (row.val + col.val) % 2 = 0 then s else !s
    let j : Fin (degree + 1) := ⟨row.val - col.val, (Nat.sub_le _ _).trans_lt row.isLt⟩
    newtonIntegerEntry a row col r c =
      if neg then -newtonMomentNumerator a j im else newtonMomentNumerator a j im := by
  intro im s neg j
  rw [newtonIntegerEntry, ite_eq_right (ne_of_gt h), ite_eq_left h, neg_one_pow_eq_ite]
  have he : Even (row.val + col.val) ↔ (row.val + col.val) % 2 = 0 := Nat.even_iff
  have hv : r ≠ c ↔ r.val ≠ c.val := not_congr Fin.ext_iff
  simp only [he, hv]
  dsimp only [neg, s]
  rw [newtonConditionalBit]
  by_cases hp : (row.val + col.val) % 2 = 0
  · rw [ite_eq_left hp, ite_eq_left hp, one_mul]
  · rw [ite_eq_right hp, ite_eq_right hp, neg_one_mul]
    by_cases hq : r.val = 0 ∧ r.val ≠ c.val
    · rw [ite_eq_left hq, ite_eq_left hq, neg_neg]
    · rw [ite_eq_right hq, ite_eq_right hq]


private theorem newtonMatrixEntry_read {q degree : ℕ} (hq : 5 * (degree + 1) < 2 ^ q)
    (a : Fin (degree + 1) → GaussianFraction) (slot : ℕ) (row col bit : Fin (2 ^ q)) :
    let h : (degree + 1) * 2 ≤ 2 ^ q := by omega
    let S := newtonMatrixWordSchedule q degree
    (newtonMatrixEntryRoute q degree slot row.val col.val bit.val).eval
      (S.contents (gaussianFractionRecordsBits a) S.depth) =
      modularBit (integerMatrixWord h (newtonIntegerArm a slot) row col) bit := by
  intro h S
  have hd : 2 * (degree + 1) = (degree + 1) * 2 := by omega
  simp only [newtonMatrixEntryRoute, integerMatrixWord, Matrix.map_apply,
    PolynomialSystems.MatrixPadding.identityPad,
    Int.coe_castRingHom, hd]
  by_cases hr : row.val < (degree + 1) * 2
  · rw [ite_eq_left hr, dite_eq_left hr]
    by_cases hc : col.val < (degree + 1) * 2
    · rw [ite_eq_left hc, dite_eq_left hc, newtonIntegerArm_apply]
      by_cases hs : col.val = slot
      · rw [ite_eq_left hs, ite_eq_left hs, newtonIntegerRightSide]
        by_cases hz : row.val = 0
        · rw [ite_eq_left hz, ite_eq_left hz, AddressedGate.eval, Int.cast_natCast]
          exact newtonMatrixWordSchedule_denominator hq a bit
        · simp [hz, AddressedGate.eval, modularBit]
      · rw [ite_eq_right hs, ite_eq_right hs]
        let i : Fin ((degree + 1) * 2) := ⟨row.val, hr⟩
        let j : Fin ((degree + 1) * 2) := ⟨col.val, hc⟩
        let r := finProdFinEquiv.symm i
        let c := finProdFinEquiv.symm j
        change (if r.1.val = c.1.val then
            if r.2.val = c.2.val then AddressedGate.copy (r.1.val * (wordSumSchedule q).width
              + bit.val)
            else .constant false
          else if c.1.val < r.1.val then
            .copy (newtonSignedWordIndex degree
              (if (r.1.val + c.1.val) % 2 = 0 then decide (r.2.val = 0 ∧ r.2.val ≠ c.2.val)
                else !(decide (r.2.val = 0 ∧ r.2.val ≠ c.2.val)))
              (decide (r.2.val ≠ c.2.val)) (r.1.val - c.1.val) * (wordSumSchedule q).width
                + bit.val)
          else .constant false).eval (S.contents (gaussianFractionRecordsBits a) S.depth) =
            modularBit (newtonIntegerEntry a r.1 c.1 r.2 c.2 : Word q) bit
        by_cases hrc : r.1 = c.1
        · have e := congrArg Fin.val hrc
          rw [ite_eq_left e, newtonIntegerEntry, ite_eq_left hrc]
          by_cases hv : r.2 = c.2
          · rw [ite_eq_left (congrArg Fin.val hv), ite_eq_left hv, AddressedGate.eval,
            Int.cast_natCast]
            exact newtonMatrixWordSchedule_diagonal hq a r.1 bit
          · have e₂ : r.2.val ≠ c.2.val := fun e => hv (Fin.ext e)
            simp [hv, e₂, AddressedGate.eval, modularBit]
        · have e : r.1.val ≠ c.1.val := fun e => hrc (Fin.ext e)
          rw [ite_eq_right e]
          by_cases hlt : c.1 < r.1
          · rw [ite_eq_left (show c.1.val < r.1.val from hlt), AddressedGate.eval,
              newtonMatrixSignedEntry a r.1 c.1 r.2 c.2 hlt]
            let neg := if (r.1.val + c.1.val) % 2 = 0 then decide (r.2.val = 0 ∧ r.2.val ≠ c.2.val)
              else !(decide (r.2.val = 0 ∧ r.2.val ≠ c.2.val))
            let im := decide (r.2.val ≠ c.2.val)
            let k : Fin (degree + 1) := ⟨r.1.val - c.1.val, (Nat.sub_le _ _).trans_lt r.1.isLt⟩
            have run := newtonMatrixWordSchedule_moment hq a k neg im bit
            change S.contents (gaussianFractionRecordsBits a) S.depth
              (newtonSignedWordIndex degree neg im k.val * (wordSumSchedule q).width + bit.val) =
                modularBit (↑(if neg then -newtonMomentNumerator a k im else
                  newtonMomentNumerator a k im) : Word q) bit
            cases hneg : neg <;> simpa only [hneg, Bool.false_eq_true, ite_false, ite_true,
              Int.cast_neg] using run
          · simp [show ¬ c.1.val < r.1.val from hlt, newtonIntegerEntry, hrc, hlt,
            AddressedGate.eval, modularBit]
    · rw [ite_eq_right hc, dite_eq_right hc, AddressedGate.eval]
      simp [modularBit]
  · rw [ite_eq_right hr, dite_eq_right hr, AddressedGate.eval]
    by_cases hc : col.val < (degree + 1) * 2
    · have hneq : row.val ≠ col.val := by omega
      simp [hc, hneq, modularBit]
    · by_cases hEq : row.val = col.val
      · have e : row = col := Fin.ext hEq
        simp [hc, e, modularBit_one]
      · have hn : row ≠ col := fun e => hEq (congrArg Fin.val e)
        simp [hc, hEq, hn, modularBit]

private theorem newtonMatrixRoute_load {q degree : ℕ} (h : 5 * (degree + 1) < 2 ^ q)
    (a : Fin (degree + 1) → GaussianFraction) (slot : ℕ) :
    let S := newtonMatrixWordSchedule q degree
    (fun w : Fin (matrixBitWidth q) =>
      (newtonMatrixRoute q degree slot w.val).eval
        (S.contents (gaussianFractionRecordsBits a) S.depth)) =
      matrixWordBits (integerMatrixWord (by omega : (degree + 1) * 2 ≤ 2 ^ q) (newtonIntegerArm
        a slot)) := by
  intro S
  funext w
  let n := 2 ^ q
  have hn : 0 < n := Nat.two_pow_pos q
  have ht : w.val / n < n * n := (Nat.div_lt_iff_lt_mul hn).mpr w.isLt
  let row : Fin n := ⟨w.val / n / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
  let col : Fin n := ⟨w.val / n % n, Nat.mod_lt _ hn⟩
  let bit : Fin n := ⟨w.val % n, Nat.mod_lt _ hn⟩
  exact newtonMatrixEntry_read h a slot row col bit

/-- Each addressed determinant gives the exact Cramer numerator or denominator. -/
theorem newtonDeterminantSchedule_contents {q degree : ℕ} (h : 5 * (degree + 1) < 2 ^ q)
    (a : Fin (degree + 1) → GaussianFraction) (slot : ℕ) (bit : Fin (2 ^ q)) :
    let S := newtonDeterminantSchedule q degree slot
    S.contents (gaussianFractionRecordsBits a) S.depth bit.val =
      modularBit ((newtonIntegerArm a slot).det : Word q) bit := by
  intro S
  let A := newtonMatrixWordSchedule q degree
  let D := PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule q ((degree + 1) * 2)
  let input := gaussianFractionRecordsBits (q := q) a
  let args := fun w : Fin (matrixBitWidth q) =>
    (newtonMatrixRoute q degree slot w.val).eval (A.contents input A.depth)
  rw [LayerSchedule.routeInto_contents]
  change D.contents args D.depth bit.val = _
  have load := newtonMatrixRoute_load h a slot
  change args = _ at load
  rw [load]
  exact integerDeterminantSchedule_contents le_rfl (by omega) _ bit

private theorem newtonMatrixIndex_branch (degree r c ri ci : ℕ) :
    (if (r + c) % 2 = 0 then if ri = 0 ∧ ri ≠ ci then 3 else 1
      else if ri = 0 ∧ ri ≠ ci then 1 else 3) * (degree + 1) +
      ((if ri ≠ ci then 1 else 0) + 2 * (r - c)) =
    newtonSignedWordIndex degree
      (if (r + c) % 2 = 0 then decide (ri = 0 ∧ ri ≠ ci) else !(decide (ri = 0 ∧ ri ≠ ci)))
      (decide (ri ≠ ci)) (r - c) := by
  dsimp only [newtonSignedWordIndex]
  rw [newtonConditionalBit]
  by_cases hi : ri ≠ ci
  · rw [ite_eq_left hi, decide_eq_true hi]
    all_goals rfl
  · rw [ite_eq_right hi, decide_eq_false hi]
    all_goals rfl

/-- The Newton determinant uses a compact directory for the diagonal and signed bank lookup. -/
theorem newtonDeterminantDirectory {q degree slot : List Bool → ℕ}
    (hq : UnaryFn q) (hd : DirectoryNat degree) (hs : DirectoryNat slot) :
    LayerDirectory (fun x => newtonDeterminantSchedule (q x) (degree x) (slot x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let d := hd.add (c 1)
  let A := newtonMatrixWordDirectory hq hd
  let D := PolynomialSystems.Berkowitz.berkowitzDeterminantDirectory hq (d.mul (c 2))
  apply A.routeInto D
  intro shape layer wire hf _ hw
  let w := n.comp hf
  let W := d.comp hf
  let k := hw.div w
  let row := k.div w
  let col := k.mod w
  let bit := hw.mod w
  let r := row.div (c 2)
  let b := col.div (c 2)
  let ri := row.mod (c 2)
  let ci := col.mod (c 2)
  let i := (r.sub b)
  let s := (ri.eq (c 0)).and (ri.eq ci).not
  let off := DirectoryNat.branch ((r.add b).mod (c 2) |>.eq (c 0))
    (DirectoryNat.branch s (c 3) (c 1)) (DirectoryNat.branch s (c 1) (c 3))
  let coord := DirectoryNat.branch (ri.eq ci).not (c 1) (c 0)
  let word := off.mul W |>.add (coord.add ((c 2).mul i))
  let stride := (wordSumDirectory hq).width.comp hf
  let zero := DirectoryGate.constant false
  let active := (c 2).mul W
  let gate := DirectoryGate.branch (row.lt active)
    (.branch (col.lt active)
      (.branch (col.eq (hs.comp hf))
        (.branch (row.eq (c 0)) (.copy (((c 5).mul W).mul stride |>.add bit)) zero)
        (.branch (r.eq b) (.branch (ri.eq ci) (.copy ((r.mul stride).add bit)) zero)
          (.branch (b.lt r) (.copy ((word.mul stride).add bit)) zero))) zero)
    (.test ((row.eq col).and (bit.eq (c 0))))
  apply gate.equal
  intro x
  dsimp only [newtonMatrixRoute, newtonMatrixEntryRoute]
  rw [← newtonMatrixIndex_branch]

end RelativizedClasses