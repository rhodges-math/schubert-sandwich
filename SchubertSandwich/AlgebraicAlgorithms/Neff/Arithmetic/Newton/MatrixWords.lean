import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.Clearing

/-! # Packed integer words for the triangular Newton equations -/

namespace RelativizedClasses

open Complexity PolynomialSystems
open scoped BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The first bank scales the diagonal, two more banks retain both signs of every
moment, and the final word holds the denominator. -/
def newtonWordBaseIndex (degree row : ℕ) : ℕ :=
  let d := degree + 1
  if row < d then 2 * d
  else if row < 3 * d then row - d
  else if row < 5 * d then row - 3 * d
  else 2 * d

private def newtonWordMultiplier (degree row : ℕ) : ℤ :=
  let d := degree + 1
  if row < d then (max 1 row : ℕ)
  else if row < 3 * d then 1
  else if row < 5 * d then -1
  else 1

private def newtonWordBaseValue {degree : ℕ} (a : Fin (degree + 1) → GaussianFraction)
    (i : ℕ) : ℤ :=
  if h : i / 2 < degree + 1 then newtonMomentNumerator a ⟨i / 2, h⟩ (decide (i % 2 = 1))
  else (newtonCommonDenominator a : ℕ)

/-- The compact multiplier gate distinguishes scaled, positive, and negative words. -/
def newtonWordOperand (q degree row term factor bit : ℕ) : AddressedGate :=
  let W := degree + 1
  if term = 0 then
    if factor = 0 then
      .copy (newtonWordBaseIndex degree row * (wordSumSchedule q).width + bit)
    else if factor = 1 then
      if row < W then .constant ((max 1 row).testBit bit)
      else if row < 3 * W then .constant (decide (bit = 0))
      else if row < 5 * W then .constant true
      else .constant (decide (bit = 0))
    else .constant (decide (bit = 0))
  else if factor = 0 then .constant false else .constant (decide (bit = 0))

/-- Multiply the base words in the parallel integer bank. -/
abbrev newtonMatrixWordSchedule (q degree : ℕ) : LayerSchedule :=
  wordProductSums (newtonClearingSchedule q degree) q
    (wordProductFactorRoute q (newtonWordOperand q degree))

private def newtonWordFactor {q degree : ℕ} (a : Fin (degree + 1) → GaussianFraction)
    (row term factor : ℕ) : Word q :=
  if term = 0 then
    if factor = 0 then (newtonWordBaseValue a (newtonWordBaseIndex degree row) : Word q)
    else if factor = 1 then (newtonWordMultiplier degree row : Word q)
    else 1
  else if factor = 0 then 0 else 1

private theorem newtonWordBaseIndex_le (degree row : ℕ) :
    newtonWordBaseIndex degree row ≤ (degree + 1) * 2 := by
  dsimp only [newtonWordBaseIndex]
  split <;> try omega
  split <;> try omega
  split <;> omega

private theorem newtonWordBase_read {q degree : ℕ} (hq : (degree + 1) * 2 < 2 ^ q)
    (a : Fin (degree + 1) → GaussianFraction) {row : ℕ} (hr : row ≤ (degree + 1) * 2)
    (bit : Fin (2 ^ q)) :
    let C := newtonClearingSchedule q degree
    C.contents (gaussianFractionRecordsBits a) C.depth (row * (wordSumSchedule q).width + bit.val) =
      modularBit (newtonWordBaseValue a row : Word q) bit := by
  intro C
  unfold newtonWordBaseValue
  by_cases h : row / 2 < degree + 1
  · rw [dite_eq_left h]
    let j : Fin (degree + 1) := ⟨row / 2, h⟩
    let b := decide (row % 2 = 1)
    have e : b.toNat + 2 * j.val = row := by
      by_cases hh : row % 2 = 1
      · simp only [b, decide_eq_true hh, Bool.toNat_true, j]
        omega
      · simp only [b, decide_eq_false hh, Bool.toNat_false, j]
        omega
    have H := newtonClearingSchedule_numerator hq a j b bit
    rw [e] at H
    exact H
  · have e : row = (degree + 1) * 2 := by omega
    rw [dite_eq_right h, Int.cast_natCast, e]
    exact newtonClearingSchedule_denominator hq a bit

private theorem newtonWordFactor_read {q degree : ℕ} (hq : (degree + 1) * 2 < 2 ^ q)
    (a : Fin (degree + 1) → GaussianFraction) (row term factor bit : Fin (2 ^ q)) :
    let C := newtonClearingSchedule q degree
    (newtonWordOperand q degree row.val term.val factor.val bit.val).eval
      (C.contents (gaussianFractionRecordsBits a) C.depth) =
      modularBit (newtonWordFactor (q := q) a row.val term.val factor.val) bit := by
  intro C
  unfold newtonWordOperand newtonWordFactor
  by_cases ht : term.val = 0
  · rw [ite_eq_left ht, ite_eq_left ht]
    by_cases hf : factor.val = 0
    · rw [ite_eq_left hf, ite_eq_left hf, AddressedGate.eval]
      exact newtonWordBase_read hq a (newtonWordBaseIndex_le _ _) bit
    · rw [ite_eq_right hf, ite_eq_right hf]
      by_cases hu : factor.val = 1
      · rw [ite_eq_left hu, ite_eq_left hu]
        unfold newtonWordMultiplier
        by_cases r₁ : row.val < degree + 1
        · rw [ite_eq_left r₁, ite_eq_left r₁, AddressedGate.eval, Int.cast_natCast]
          exact (modularBit_natCast _ bit).symm
        · rw [ite_eq_right r₁, ite_eq_right r₁]
          by_cases r₃ : row.val < 3 * (degree + 1)
          · rw [ite_eq_left r₃, ite_eq_left r₃, AddressedGate.eval, Int.cast_one, modularBit_one]
          · rw [ite_eq_right r₃, ite_eq_right r₃]
            by_cases r₅ : row.val < 5 * (degree + 1)
            · rw [ite_eq_left r₅, ite_eq_left r₅, AddressedGate.eval, Int.cast_neg, Int.cast_one]
              have he := modularBit_complement (0 : Word q) bit
              change modularBit (-(0 : Word q) - 1) bit = _ at he
              simpa only [neg_zero, zero_sub, modularBit, ZMod.val_zero, Nat.zero_testBit,
                Bool.not_false] using he.symm
            · rw [ite_eq_right r₅, ite_eq_right r₅, AddressedGate.eval, Int.cast_one,
              modularBit_one]
      · rw [ite_eq_right hu, ite_eq_right hu, AddressedGate.eval, modularBit_one]
  · rw [ite_eq_right ht, ite_eq_right ht]
    by_cases hf : factor.val = 0
    · simp [hf, AddressedGate.eval, modularBit]
    · rw [ite_eq_right hf, ite_eq_right hf, AddressedGate.eval, modularBit_one]

private theorem newtonWordFactor_term {q degree : ℕ} (hq : 2 ≤ 2 ^ q)
    (a : Fin (degree + 1) → GaussianFraction) (row term : Fin (2 ^ q)) :
    (∏ f ∈ Finset.range (2 ^ q), newtonWordFactor (q := q) a row.val term.val f) =
      if term.val = 0 then
        (newtonWordBaseValue a (newtonWordBaseIndex degree row.val) : Word q) *
          (newtonWordMultiplier degree row.val : Word q) else 0 := by
  by_cases ht : term.val = 0
  · rw [ite_eq_left ht]
    calc
      _ = ∏ f ∈ Finset.range 2, newtonWordFactor (q := q) a row.val term.val f := by
        symm
        apply Finset.prod_subset (Finset.range_mono hq)
        intro i _ hi
        have hi₀ : i ≠ 0 := fun e => hi (Finset.mem_range.mpr (e ▸ (by decide : 0 < 2)))
        have hi₁ : i ≠ 1 := fun e => hi (Finset.mem_range.mpr (e ▸ (by decide : 1 < 2)))
        simp [newtonWordFactor, ht, hi₀, hi₁]
      _ = _ := by
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
        simp [newtonWordFactor, ht]
  · rw [ite_eq_right ht]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.two_pow_pos q))
      (by simp only [newtonWordFactor, ite_eq_right ht, ite_true])

private theorem newtonMatrixWordSchedule_word {q degree : ℕ}
    (hq : (degree + 1) * 2 < 2 ^ q) (a : Fin (degree + 1) → GaussianFraction)
    (row bit : Fin (2 ^ q)) :
    let S := newtonMatrixWordSchedule q degree
    S.contents (gaussianFractionRecordsBits a) S.depth (row.val * (wordSumSchedule q).width
      + bit.val) =
      modularBit ((newtonWordBaseValue a (newtonWordBaseIndex degree row.val) : Word q) *
        (newtonWordMultiplier degree row.val : Word q)) bit := by
  intro S
  have h₂ : 2 ≤ 2 ^ q := by omega
  rw [wordProductSums_routedContents (source := newtonClearingSchedule q degree)
    (factor := newtonWordOperand q degree) (gaussianFractionRecordsBits a)
    (newtonWordFactor a) (newtonWordFactor_read hq a) row bit]
  congr 1
  simp_rw [newtonWordFactor_term h₂]
  rw [Finset.sum_eq_single (0 : Fin (2 ^ q))]
  · rfl
  · intro i _ hi
    exact ite_eq_right (fun h => hi (Fin.ext h))
  · simp

/-- The diagonal word contains the common denominator scaled by the row index. -/
theorem newtonMatrixWordSchedule_diagonal {q degree : ℕ} (hq : 5 * (degree + 1) < 2 ^ q)
    (a : Fin (degree + 1) → GaussianFraction) (i : Fin (degree + 1)) (bit : Fin (2 ^ q)) :
    let S := newtonMatrixWordSchedule q degree
    S.contents (gaussianFractionRecordsBits a) S.depth (i.val * (wordSumSchedule q).width +
      bit.val) =
      modularBit ((max 1 i.val * newtonCommonDenominator a : ℕ) : Word q) bit := by
  intro S
  have hw : (degree + 1) * 2 < 2 ^ q := by omega
  let row : Fin (2 ^ q) := ⟨i.val, i.isLt.trans (by omega)⟩
  rw [newtonMatrixWordSchedule_word hw a row bit]
  congr 1
  simp only [row, newtonWordBaseIndex, newtonWordMultiplier, ite_eq_left i.isLt,
    newtonWordBaseValue, Int.cast_natCast, Nat.cast_mul]
  rw [dite_eq_right (by omega)]
  simp [mul_comm]

/-- A selected sign and coordinate determine one of the two lifted moment banks. -/
def newtonSignedWordIndex (degree : ℕ) (negative imag : Bool) (moment : ℕ) : ℕ :=
  (if negative then 3 else 1) * (degree + 1) + (imag.toNat + 2 * moment)

/-- The signed bank supplies both choices of sign without another arithmetic layer. -/
theorem newtonMatrixWordSchedule_moment {q degree : ℕ} (hq : 5 * (degree + 1) < 2 ^ q)
    (a : Fin (degree + 1) → GaussianFraction) (j : Fin (degree + 1)) (neg im : Bool) (bit : Fin
      (2 ^ q)) :
    let S := newtonMatrixWordSchedule q degree
    S.contents (gaussianFractionRecordsBits a) S.depth
      (newtonSignedWordIndex degree neg im j.val * (wordSumSchedule q).width + bit.val) =
      modularBit ((if neg then -newtonMomentNumerator a j im else newtonMomentNumerator a j im)
        : Word q) bit := by
  intro S
  let r := newtonSignedWordIndex degree neg im j.val
  have h : r < 2 ^ q := by
    have hj := j.isLt
    cases neg <;> cases im <;> simp only [r, newtonSignedWordIndex, Bool.false_eq_true, ite_false,
      ite_true, Bool.toNat_false, Bool.toNat_true] <;> omega
  let row : Fin (2 ^ q) := ⟨r, h⟩
  have hw : (degree + 1) * 2 < 2 ^ q := by omega
  have hh := newtonMatrixWordSchedule_word hw a row bit
  rw [hh]
  congr 1
  have hj := j.isLt
  let k := im.toNat + 2 * j.val
  have hk : k < 2 * (degree + 1) := by
    cases im <;> simp only [k, Bool.toNat_false, Bool.toNat_true] <;> omega
  have ebase : newtonWordBaseIndex degree row.val = k := by
    cases neg
    · change newtonWordBaseIndex degree (1 * (degree + 1) + k) = _
      rw [Nat.one_mul, newtonWordBaseIndex, ite_eq_right (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left]
    · change newtonWordBaseIndex degree (3 * (degree + 1) + k) = _
      rw [newtonWordBaseIndex, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left
        (by omega),
        Nat.add_sub_cancel_left]
  have emul : newtonWordMultiplier degree row.val = if neg then -1 else 1 := by
    cases neg
    · change newtonWordMultiplier degree (1 * (degree + 1) + k) = 1
      rw [Nat.one_mul, newtonWordMultiplier, ite_eq_right (by omega), ite_eq_left (by omega)]
    · change newtonWordMultiplier degree (3 * (degree + 1) + k) = -1
      rw [newtonWordMultiplier, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left
        (by omega)]
  have ediv : k / 2 = j.val := by
    cases im <;> simp only [k, Bool.toNat_false, Bool.toNat_true] <;> omega
  have emod : decide (k % 2 = 1) = im := by
    cases im
    · exact decide_eq_false (by change ¬ (0 + 2 * j.val) % 2 = 1; omega)
    · exact decide_eq_true (by change (1 + 2 * j.val) % 2 = 1; omega)
  rw [ebase, emul, newtonWordBaseValue, ediv, dite_eq_left hj, emod]
  cases neg <;> simp

/-- The distinguished final word supplies the constant in the right-hand side. -/
theorem newtonMatrixWordSchedule_denominator {q degree : ℕ} (hq : 5 * (degree + 1) < 2 ^ q)
    (a : Fin (degree + 1) → GaussianFraction) (bit : Fin (2 ^ q)) :
    let S := newtonMatrixWordSchedule q degree
    S.contents (gaussianFractionRecordsBits a) S.depth
      (5 * (degree + 1) * (wordSumSchedule q).width + bit.val) =
      modularBit (newtonCommonDenominator a : Word q) bit := by
  intro S
  let row : Fin (2 ^ q) := ⟨5 * (degree + 1), hq⟩
  rw [newtonMatrixWordSchedule_word (by omega) a row bit]
  congr 1
  simp only [row, newtonWordBaseIndex, newtonWordMultiplier]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  simp only [newtonWordBaseValue, dite_eq_right (by omega : ¬ 2 * (degree + 1) / 2 < degree + 1),
    Int.cast_natCast, Int.cast_one, mul_one]

/-- The arithmetic stage has a descriptor for each of its compact register addresses. -/
theorem newtonMatrixWordDirectory {q degree : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat
    degree) :
    LayerDirectory (fun x => newtonMatrixWordSchedule (q x) (degree x)) := by
  apply wordProductSumsDirectory (newtonClearingDirectory hq hd) hq
  apply wordProductFactorDirectory hq
  intro shape row term factor bit hs hr ht hf hb
  let c := DirectoryNat.constant
  let d := (hd.comp hs).add (c 1)
  let x₂ := (c 2).mul d
  let x₃ := (c 3).mul d
  let x₅ := (c 5).mul d
  let one := DirectoryGate.test (hb.eq (c 0))
  let ix := DirectoryNat.branch (hr.lt d) x₂
    (DirectoryNat.branch (hr.lt x₃) (hr.sub d)
      (DirectoryNat.branch (hr.lt x₅) (hr.sub x₃) x₂))
  let k := (wordSumDirectory hq).width.comp hs
  exact .branch (ht.eq (c 0))
    (.branch (hf.eq (c 0)) (.copy ((ix.mul k).add hb))
      (.branch (hf.eq (c 1))
        (.branch (hr.lt d) (DirectoryGate.test (((c 1).max hr).testBit hb))
          (.branch (hr.lt x₃) one (.branch (hr.lt x₅) (DirectoryGate.constant true) one)))
        one))
    (.branch (hf.eq (c 0)) (DirectoryGate.constant false) one)

end RelativizedClasses