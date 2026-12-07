import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.Integers
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionRecords
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.FactorBankRouting
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.ProductBank
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames

/-! # Simultaneously clear the denominators of all Gaussian moments -/

namespace RelativizedClasses

open Complexity PolynomialSystems Finset
open scoped BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- One product forms each cleared numerator and a final row forms the common denominator. -/
def newtonClearingOperand (q degree row term factor bit : ℕ) : AddressedGate :=
  if term = 0 then
    if factor ≤ degree then
      let coord := if row / 2 = factor then row % 2 else 2
      .copy (factor * (3 * 2 ^ q) + (coord * 2 ^ q + bit))
    else .constant (decide (bit = 0))
  else if factor = 0 then .constant false
  else .constant (decide (bit = 0))

/-- There is one output word per moment coordinate and one word at row 2*(degree+1). -/
abbrev newtonClearingSchedule (q degree : ℕ) : LayerSchedule :=
  wordProductSums (bitSource ((degree + 1) * (3 * 2 ^ q))) q
    (wordProductFactorRoute q (newtonClearingOperand q degree))

private def newtonClearingValue {q degree : ℕ} (a : Fin (degree + 1) → GaussianFraction)
    (row term factor : ℕ) : Word q :=
  if term = 0 then
    if h : factor < degree + 1 then
      if row / 2 = factor then
        if row % 2 = 0 then (a ⟨factor, h⟩).real else (a ⟨factor, h⟩).imag
      else (a ⟨factor, h⟩).denominator
    else 1
  else if factor = 0 then 0 else 1

private theorem newtonClearingOperand_correct {q degree : ℕ}
    (a : Fin (degree + 1) → GaussianFraction) (row term factor bit : Fin (2 ^ q)) :
    (newtonClearingOperand q degree row.val term.val factor.val bit.val).eval
      ((bitSource ((degree + 1) * (3 * 2 ^ q))).contents (gaussianFractionRecordsBits a) 0) =
      modularBit (newtonClearingValue (q := q) a row.val term.val factor.val) bit := by
  unfold newtonClearingOperand newtonClearingValue
  by_cases ht : term.val = 0
  · rw [ite_eq_left ht, ite_eq_left ht]
    by_cases hf : factor.val < degree + 1
    · rw [ite_eq_left (Nat.le_of_lt_succ hf), dite_eq_left hf]
      let f : Fin (degree + 1) := ⟨factor.val, hf⟩
      by_cases hs : row.val / 2 = factor.val
      · rw [ite_eq_left hs, ite_eq_left hs, AddressedGate.eval]
        by_cases hc : row.val % 2 = 0
        · rw [hc, ite_eq_left rfl]
          exact gaussianFractionRecordsBits_at a f 0 bit
        · have h : row.val % 2 = 1 := by omega
          rw [h, ite_eq_right (by decide : (1 : ℕ) ≠ 0)]
          exact gaussianFractionRecordsBits_at a f 1 bit
      · rw [ite_eq_right hs, ite_eq_right hs, AddressedGate.eval]
        have hh := gaussianFractionRecordsBits_at a f (2 : Fin 3) bit
        change _ = modularBit (((a f).denominator : ℤ) : Word q) bit at hh
        rw [Int.cast_natCast] at hh
        exact hh
    · rw [ite_eq_right (fun h => hf (Nat.lt_succ_of_le h)), dite_eq_right hf, AddressedGate.eval,
      modularBit_one]
  · rw [ite_eq_right ht, ite_eq_right ht]
    split
    · simp only [AddressedGate.eval, modularBit, ZMod.val_zero, Nat.zero_testBit]
    · rw [AddressedGate.eval, modularBit_one]

private theorem newtonClearingTerm {q degree : ℕ}
    (a : Fin (degree + 1) → GaussianFraction) (row term : Fin (2 ^ q)) :
    (∏ j ∈ Finset.range (2 ^ q), newtonClearingValue (q := q) a row.val term.val j) =
      if term.val = 0 then ∏ j ∈ Finset.range (2 ^ q), newtonClearingValue (q := q) a row.val
        0 j else 0 := by
  by_cases ht : term.val = 0
  · rw [ht, ite_eq_left rfl]
  · rw [ite_eq_right ht]
    exact Finset.prod_eq_zero (Finset.mem_range.mpr (Nat.two_pow_pos q))
      (by simp only [newtonClearingValue, ite_eq_right ht, ite_true])

private theorem newtonClearingSchedule_word {q degree : ℕ}
    (a : Fin (degree + 1) → GaussianFraction) (row bit : Fin (2 ^ q)) :
    let S := newtonClearingSchedule q degree
    S.contents (gaussianFractionRecordsBits a) S.depth (row.val * (wordSumSchedule q).width
      + bit.val) =
      modularBit (∏ j ∈ Finset.range (2 ^ q), newtonClearingValue (q := q) a row.val 0 j) bit := by
  intro S
  rw [wordProductSums_routedContents (source := bitSource ((degree + 1) * (3 * 2 ^ q)))
    (factor := newtonClearingOperand q degree) (gaussianFractionRecordsBits a)
    (newtonClearingValue a) (newtonClearingOperand_correct a) row bit]
  congr 1
  simp_rw [newtonClearingTerm]
  rw [Finset.sum_eq_single (0 : Fin (2 ^ q))]
  · rfl
  · intro i _ hi
    exact ite_eq_right (fun h => hi (Fin.ext h))
  · simp

private theorem newtonClearingWord_product {q degree : ℕ}
    (hd : degree + 1 ≤ 2 ^ q) (a : Fin (degree + 1) → GaussianFraction) (row : ℕ) :
    (∏ j ∈ Finset.range (2 ^ q), newtonClearingValue (q := q) a row 0 j) =
      ∏ j : Fin (degree + 1), if row / 2 = j.val then
        if row % 2 = 0 then ((a j).real : Word q) else (a j).imag
      else (a j).denominator := by
  calc
    _ = ∏ j ∈ Finset.range (degree + 1), newtonClearingValue (q := q) a row 0 j := by
      symm
      apply Finset.prod_subset (Finset.range_mono hd)
      intro i _ hi
      have h : ¬i < degree + 1 := fun h => hi (Finset.mem_range.mpr h)
      simp only [newtonClearingValue, ite_true, dite_eq_right h]
    _ = _ := by
      rw [← Fin.prod_univ_eq_prod_range]
      apply Finset.prod_congr rfl
      intro i _
      simp only [newtonClearingValue, ite_true, dite_eq_left i.isLt]


/-- Reading the final active row gives the exact common denominator modulo the arithmetic word. -/
theorem newtonClearingSchedule_denominator {q degree : ℕ}
    (h : (degree + 1) * 2 < 2 ^ q) (a : Fin (degree + 1) → GaussianFraction)
    (bit : Fin (2 ^ q)) :
    let S := newtonClearingSchedule q degree
    S.contents (gaussianFractionRecordsBits a) S.depth (((degree + 1) * 2) *
      (wordSumSchedule q).width + bit.val) =
      modularBit (newtonCommonDenominator a : Word q) bit := by
  intro S
  let row : Fin (2 ^ q) := ⟨(degree + 1) * 2, h⟩
  have hh : degree + 1 ≤ 2 ^ q := by omega
  rw [newtonClearingSchedule_word a row bit, newtonClearingWord_product hh]
  congr 1
  rw [newtonCommonDenominator, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i _
  have hne : row.val / 2 ≠ i.val := by
    have hi := i.isLt
    change ((degree + 1) * 2) / 2 ≠ i.val
    omega
  exact ite_eq_right hne

/-- Two consecutive output rows hold the real and imaginary integer numerator of a moment. -/
theorem newtonClearingSchedule_numerator {q degree : ℕ}
    (h : (degree + 1) * 2 < 2 ^ q) (a : Fin (degree + 1) → GaussianFraction)
    (moment : Fin (degree + 1)) (imag : Bool) (bit : Fin (2 ^ q)) :
    let S := newtonClearingSchedule q degree
    S.contents (gaussianFractionRecordsBits a) S.depth
      ((imag.toNat + 2 * moment.val) * (wordSumSchedule q).width + bit.val) =
      modularBit (newtonMomentNumerator a moment imag : Word q) bit := by
  intro S
  let row : Fin (2 ^ q) := ⟨imag.toNat + 2 * moment.val, by
    have hm := moment.isLt
    cases imag <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega⟩
  have hh : degree + 1 ≤ 2 ^ q := by omega
  rw [newtonClearingSchedule_word a row bit, newtonClearingWord_product hh]
  congr 1
  have hd : row.val / 2 = moment.val := by
    change (imag.toNat + 2 * moment.val) / 2 = _
    cases imag <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have hm : row.val % 2 = imag.toNat := by
    change (imag.toNat + 2 * moment.val) % 2 = imag.toNat
    cases imag <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  rw [hd, hm, newtonMomentNumerator, Int.cast_mul, Int.cast_natCast, Nat.cast_prod]
  have e (j : Fin (degree + 1)) : moment.val = j.val ↔ j = moment :=
    ⟨fun e => Fin.ext e.symm, fun e => by rw [e]⟩
  simp_rw [e]
  let v (i : Fin (degree + 1)) : Word q :=
    if imag.toNat = 0 then (a i).real else (a i).imag
  change (∏ i, if i = moment then v i else ((a i).denominator : Word q)) = _
  calc
    _ = ∏ i, if i = moment then v moment else ((a i).denominator : Word q) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i = moment <;> simp [hi]
    _ = _ := by
      rw [PolynomialSystems.product_replaceFactor]
      cases imag <;> simp [v]

/-- The compact descriptor clears the same three addressed fraction fields. -/
theorem newtonClearingDirectory {q degree : List Bool → ℕ} (hq : UnaryFn q) (hd : DirectoryNat
    degree) :
    LayerDirectory (fun x => newtonClearingSchedule (q x) (degree x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  apply wordProductSumsDirectory (LayerDirectory.source ((hd.add (c 1)).mul ((c 3).mul n))) hq
  apply wordProductFactorDirectory hq
  intro shape row term factor bit hs hr ht hf hb
  let w := n.comp hs
  let coord := DirectoryNat.branch ((hr.div (c 2)).eq hf) (hr.mod (c 2)) (c 2)
  let one := DirectoryGate.test (hb.eq (c 0))
  exact .branch (ht.eq (c 0))
    (.branch (hf.le (hd.comp hs)) (.copy ((hf.mul ((c 3).mul w)).add ((coord.mul w).add hb))) one)
    (.branch (hf.eq (c 0)) (DirectoryGate.constant false) one)

end RelativizedClasses
