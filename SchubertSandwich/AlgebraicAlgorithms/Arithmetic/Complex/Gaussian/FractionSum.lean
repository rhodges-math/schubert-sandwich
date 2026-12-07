import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.SumDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.ProductBank

/-! # Sum both coordinates over one positive product of denominators -/

namespace RelativizedClasses

open PolynomialSystems Complexity
open scoped BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Read the chosen signed numerator while retaining the common denominator. -/
def fractionSumInputNumerator (imag : Bool) (x : GaussianFraction) : ℤ :=
  if imag then x.imag else x.real

/-- Two disjoint sums use the same denominators and different numerator words. -/
abbrev gaussianFractionSumSchedule (q t : ℕ) : LayerSchedule :=
  (fractionSumSchedule q t).replicate 2

/-- Load the two coordinate streams in order. -/
def gaussianFractionSumInputs {q t : ℕ} (terms : Fin (2 ^ t) → GaussianFraction) :
    Fin (gaussianFractionSumSchedule q t).literalCount → Bool :=
  (fractionSumSchedule q t).packBlocks (fun c : Fin 2 =>
    fractionRowInputs (fun i => (fractionSumInputNumerator (decide (c.val = 1)) (terms i) : Word q))
      (fun i => ((terms i).denominator : Word q)))

/-- The two fraction streams are padded in the same layout as the corresponding schedules. -/
theorem gaussianFractionSumInputs_at {q t : ℕ} (args : Fin (2 ^ t) → GaussianFraction)
    (axis : Fin 2) (bit : Fin (fractionSumSchedule q t).width) :
    gaussianFractionSumInputs args
        ⟨axis.val * (fractionSumSchedule q t).width + bit.val, block_address_lt axis bit⟩ =
      if h : bit.val < (fractionSumSchedule q t).literalCount then
        fractionRowInputs (fun j => (↑(if axis.val = 1 then (args j).imag else (args j).real)
          : Word q))
          (fun j => (args j).denominator) ⟨bit.val, h⟩
      else false := by
  unfold gaussianFractionSumInputs
  simp only [LayerSchedule.packBlocks, block_address_div axis bit, block_address_mod axis bit]
  by_cases h : axis.val = 1 <;> simp [fractionSumInputNumerator, h]

/-- The low word in each block is the indicated exact numerator. -/
theorem gaussianFractionSumSchedule_numerator {q t : ℕ} (ht : t ≤ q)
    (terms : Fin (2 ^ t) → GaussianFraction) (imag : Bool) (bit : Fin (2 ^ q)) :
    (gaussianFractionSumSchedule q t).contents (gaussianFractionSumInputs terms)
      (gaussianFractionSumSchedule q t).depth (imag.toNat * (fractionSumSchedule q t).width
        + bit.val) =
      modularBit (fractionSumInputNumerator imag (GaussianFraction.sumBank terms) : Word q)
        bit := by
  let S := fractionSumSchedule q t
  let i : Fin 2 := ⟨imag.toNat, by cases imag <;> decide⟩
  let j : Fin S.resultCount := ⟨bit.val, by
    have h := bit.isLt
    change bit.val < 2 * 2 ^ q
    omega⟩
  let k := j.castLE S.resultCount_le
  change (S.replicate 2).contents (gaussianFractionSumInputs terms) S.depth (i.val * S.width
    + k.val) = _
  rw [gaussianFractionSumInputs, S.replicate_contents _ S.depth i k]
  change S.contents _ S.depth j.val = _
  rw [← S.eval_eq_contents _ j, fractionSumSchedule_eval ht]
  have h : decide (i.val = 1) = imag := by cases imag <;> rfl
  have hbit : j.val < 2 ^ q := bit.isLt
  simp only [h, carryInputs, dite_eq_left hbit]
  congr 1
  have norm :
      fractionSumInputNumerator imag (GaussianFraction.sumBank terms) =
        fractionSumNumerator (fun i => fractionSumInputNumerator imag (terms i)) (fun i =>
          (terms i).denominator) := by
    cases imag <;> rfl
  rw [norm, fractionSumNumerator_eq_bank, Int.cast_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Int.cast_prod]
  apply Finset.prod_congr rfl
  intro c _
  by_cases h : r.val = c.val
  · have he : r = c := Fin.ext h
    subst c
    simp
  · have he : c ≠ r := fun he => h (congrArg Fin.val he.symm)
    simp [h, he]

/-- The high word of the real block is the exact common denominator. -/
theorem gaussianFractionSumSchedule_denominator {q t : ℕ} (ht : t ≤ q)
    (terms : Fin (2 ^ t) → GaussianFraction) (bit : Fin (2 ^ q)) :
    (gaussianFractionSumSchedule q t).contents (gaussianFractionSumInputs terms)
      (gaussianFractionSumSchedule q t).depth (2 ^ q + bit.val) =
      modularBit ((GaussianFraction.sumBank terms).denominator : Word q) bit := by
  let S := fractionSumSchedule q t
  let j : Fin S.resultCount := ⟨2 ^ q + bit.val, by
    have h := bit.isLt
    change 2 ^ q + bit.val < 2 * 2 ^ q
    omega⟩
  let k := j.castLE S.resultCount_le
  have haddr : 2 ^ q + bit.val = (0 : Fin 2).val * S.width + k.val := by
    change 2 ^ q + bit.val = 0 * S.width + (2 ^ q + bit.val)
    rw [zero_mul, zero_add]
  rw [haddr]
  change (S.replicate 2).contents (gaussianFractionSumInputs terms) S.depth ((0 : Fin 2).val *
    S.width + k.val) = _
  rw [gaussianFractionSumInputs, S.replicate_contents _ S.depth (0 : Fin 2) k]
  change S.contents _ S.depth j.val = _
  rw [← S.eval_eq_contents _ j, fractionSumSchedule_eval ht]
  have hi : ¬ j.val < 2 ^ q := by change ¬ 2 ^ q + bit.val < 2 ^ q; omega
  simp only [carryInputs, dite_eq_right hi, j, Nat.add_sub_cancel_left]
  change modularBit _ bit = modularBit ((fractionSumDenominator fun i => (terms i).denominator)
    : Word q) bit
  rw [fractionSumDenominator, Nat.cast_prod]

/-- The two component sums share the same fixed-index description. -/
theorem gaussianFractionSumDirectory {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) :
    LayerDirectory (fun x => gaussianFractionSumSchedule (q x) (t x)) :=
  (fractionSumDirectory hq ht).replicate (DirectoryNat.constant 2)

end RelativizedClasses
