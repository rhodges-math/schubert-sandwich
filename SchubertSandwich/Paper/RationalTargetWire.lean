import SchubertSandwich.Paper.RationalTargetGeometry
import SchubertSandwich.Encodings.FixedFieldFP
import SchubertSandwich.LinearProgramming.Vectors.Loop
import SchubertSandwich.LinearProgramming.Words.Bounds

/-! # A binary rational target vector

One width is given in unary. At each coordinate the three binary fields
give the positive and negative parts of the numerator and the denominator
minus one. The shared denominator is the product of the decoded denominators.
Each scaled numerator uses the product omitting its own denominator.
-/

namespace Sandwich

open Complexity Encodings LinearProgramming
open scoped BigOperators

/-- The width of the three integer fields at a coordinate of the rational target. -/
def rationalTargetFieldWidth (bits : List Bool) : ℕ := (pairFst bits).length

private def targetField (bits : List Bool) (i : ℕ) : ℕ :=
  fixedFieldValue (rationalTargetFieldWidth bits) (pairSnd bits) i

/-- The signed numerator represented by two unsigned fields. -/
def rationalTargetCoordinateNum (bits : List Bool) (i : ℕ) : ℤ :=
  (targetField bits (3 * i) : ℤ) - targetField bits (3 * i + 1)

/-- The positive denominator represented by an unsigned field plus one. -/
def rationalTargetCoordinateDen (bits : List Bool) (i : ℕ) : ℤ :=
  (targetField bits (3 * i + 2) : ℤ) + 1

/-- The common denominator of the decoded target vector. -/
def rationalTargetCommonDen (bits : List Bool) (d : ℕ) : ℤ :=
  ∏ i ∈ Finset.range d, rationalTargetCoordinateDen bits i

private def withoutCoordinateDen (bits : List Bool) (i j : ℕ) : ℤ :=
  if j = i then 1 else rationalTargetCoordinateDen bits j

/-- The signed numerator at the common denominator of the decoded target vector. -/
def rationalTargetCommonNum (bits : List Bool) (d i : ℕ) : ℤ :=
  rationalTargetCoordinateNum bits i *
    ∏ j ∈ Finset.range d, withoutCoordinateDen bits i j

private theorem coordinateDen_pos (bits : List Bool) (i : ℕ) :
    0 < rationalTargetCoordinateDen bits i := by
  unfold rationalTargetCoordinateDen
  positivity

/-- The shared target denominator is positive on every binary input. -/
theorem rationalTargetCommonDen_pos (bits : List Bool) (d : ℕ) :
    0 < rationalTargetCommonDen bits d :=
  Finset.prod_pos fun i _ => coordinateDen_pos bits i

private theorem commonDen_split (bits : List Bool) {d i : ℕ} (hi : i < d) :
    rationalTargetCommonDen bits d = rationalTargetCoordinateDen bits i *
      ∏ j ∈ Finset.range d, withoutCoordinateDen bits i j := by
  unfold rationalTargetCommonDen
  calc
    _ = ∏ j ∈ Finset.range d,
        (if j = i then rationalTargetCoordinateDen bits j else 1) *
          withoutCoordinateDen bits i j := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i <;> simp [withoutCoordinateDen, h]
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq', Finset.mem_range.mpr hi]

/-- Taking a common denominator preserves every coordinate fraction. -/
theorem rationalTargetCommon_fraction (bits : List Bool) {d i : ℕ} (hi : i < d) :
    (rationalTargetCommonNum bits d i : ℚ) / (rationalTargetCommonDen bits d : ℚ) =
      (rationalTargetCoordinateNum bits i : ℚ) / (rationalTargetCoordinateDen bits i : ℚ) := by
  have honly : 0 < ∏ j ∈ Finset.range d, withoutCoordinateDen bits i j := by
    apply Finset.prod_pos
    intro j _
    unfold withoutCoordinateDen
    split_ifs
    · decide
    · exact coordinateDen_pos bits j
  unfold rationalTargetCommonNum
  rw [commonDen_split bits hi]
  simp only [Int.cast_mul]
  have ha : ((∏ j ∈ Finset.range d, withoutCoordinateDen bits i j : ℤ) : ℚ) ≠ 0 := by
    exact_mod_cast honly.ne'
  exact mul_div_mul_right _ _ ha

private theorem targetField_lt (bits : List Bool) (i : ℕ) :
    targetField bits i < 2 ^ rationalTargetFieldWidth bits :=
  fixedFieldValue_lt _ _ _

private theorem coordinateDen_bound (bits : List Bool) (i : ℕ) :
    |rationalTargetCoordinateDen bits i| ≤ (2 : ℤ) ^ rationalTargetFieldWidth bits := by
  rw [abs_of_pos (coordinateDen_pos bits i)]
  unfold rationalTargetCoordinateDen
  exact_mod_cast Nat.succ_le_of_lt (targetField_lt bits (3 * i + 2))

private theorem coordinateNum_bound (bits : List Bool) (i : ℕ) :
    |rationalTargetCoordinateNum bits i| ≤ (2 : ℤ) ^ (2 * rationalTargetFieldWidth bits + 1) := by
  have hb (j : ℕ) :
      |(targetField bits j : ℤ)| ≤ (2 : ℤ) ^ rationalTargetFieldWidth bits := by
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    exact_mod_cast (targetField_lt bits j).le
  unfold rationalTargetCoordinateNum
  rw [two_mul]
  exact abs_sub_le_two_pow (hb _) (hb _)

private theorem abs_prod_range_le {f : ℕ → ℤ} (d b : ℕ)
    (hf : ∀ j < d, |f j| ≤ (2 : ℤ) ^ b) :
    |∏ j ∈ Finset.range d, f j| ≤ (2 : ℤ) ^ (d * b) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, abs_mul, Nat.succ_mul, pow_add]
    exact mul_le_mul (ih fun j hj => hf j (by omega)) (hf d (by omega))
      (abs_nonneg _) (by positivity)

/-- The common denominator's bit bound is polynomial in dimension and field width. -/
theorem rationalTargetCommonDen_bound (bits : List Bool) (d : ℕ) :
    |rationalTargetCommonDen bits d| ≤ (2 : ℤ) ^ (d * rationalTargetFieldWidth bits) :=
  abs_prod_range_le d _ fun j _ => coordinateDen_bound bits j

/-- The scaled signed numerators obey a uniform bound on their bit length. -/
theorem rationalTargetCommonNum_bound (bits : List Bool) (d i : ℕ) :
    |rationalTargetCommonNum bits d i| ≤
      (2 : ℤ) ^ (2 * rationalTargetFieldWidth bits + 1 + d * rationalTargetFieldWidth bits) := by
  apply abs_mul_le_two_pow (coordinateNum_bound bits i)
  apply abs_prod_range_le
  intro j _
  unfold withoutCoordinateDen
  split_ifs
  · simp only [abs_one]
    exact one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)
  · exact coordinateDen_bound bits j

/-- The field width can be read from every polynomial-time target-code projection. -/
theorem rationalTargetFieldWidth_unary {Y : List Bool → List Bool} (hY : Y ∈ FP) :
    UnaryFn fun z => rationalTargetFieldWidth (Y z) :=
  UnaryFn.length (mem_FP_comp hY pairFst_mem_FP)

private theorem targetField_wordFn {Y : List Bool → List Bool} {W I : List Bool → ℕ}
    (hY : Y ∈ FP) (hW : UnaryFn W) (hI : UnaryFn I)
    (hwidth : ∀ z, rationalTargetFieldWidth (Y z) ≤ W z) :
    WordFn W fun z => (targetField (Y z) (I z) : ℤ) :=
  fixedFieldValue_wordFn (rationalTargetFieldWidth_unary hY) hW hI
    (mem_FP_comp hY pairSnd_mem_FP) hwidth

private theorem coordinateDen_wordFn {Y : List Bool → List Bool} {W I : List Bool → ℕ}
    (hY : Y ∈ FP) (hW : UnaryFn W) (hI : UnaryFn I)
    (hwidth : ∀ z, rationalTargetFieldWidth (Y z) ≤ W z) :
    WordFn W fun z => rationalTargetCoordinateDen (Y z) (I z) :=
  (targetField_wordFn hY hW (((UnaryFn.const 3).mul hI).add (UnaryFn.const 2)) hwidth).add
    (WordFn.const hW 1)

/-- The common denominator is computed by a word product over the target coordinates. -/
theorem rationalTargetCommonDen_wordFn {Y : List Bool → List Bool} {W D : List Bool → ℕ}
    (hY : Y ∈ FP) (hW : UnaryFn W) (hD : UnaryFn D)
    (hwidth : ∀ z, rationalTargetFieldWidth (Y z) ≤ W z) :
    WordFn W fun z => rationalTargetCommonDen (Y z) (D z) :=
  WordFn.prod hW hD
    (coordinateDen_wordFn (mem_FP_comp pairFst_mem_FP hY) (hW.comp pairFst_mem_FP)
      UnaryFn.idx (fun z => hwidth (pairFst z)))

/-- Each scaled numerator is computed by multiplying the remaining denominators. -/
theorem rationalTargetCommonNum_wordFn {Y : List Bool → List Bool} {W D I : List Bool → ℕ}
    (hY : Y ∈ FP) (hW : UnaryFn W) (hD : UnaryFn D) (hI : UnaryFn I)
    (hwidth : ∀ z, rationalTargetFieldWidth (Y z) ≤ W z) :
    WordFn W fun z => rationalTargetCommonNum (Y z) (D z) (I z) := by
  have hi := (UnaryFn.const 3).mul hI
  have hnum := (targetField_wordFn hY hW hi hwidth).sub
    (targetField_wordFn hY hW (hi.add (UnaryFn.const 1)) hwidth)
  have hcut := hI.comp pairFst_mem_FP
  have hden := coordinateDen_wordFn (mem_FP_comp pairFst_mem_FP hY) (hW.comp pairFst_mem_FP)
    UnaryFn.idx (fun z => hwidth (pairFst z))
  have hterm := WordFn.ite (FPPred.eq UnaryFn.idx hcut) (WordFn.const hden.width 1) hden
  exact hnum.mul (WordFn.prod hW hD hterm)

end Sandwich
