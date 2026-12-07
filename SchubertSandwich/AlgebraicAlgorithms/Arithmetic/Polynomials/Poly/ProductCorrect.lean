import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.WithDenominator
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.PackedTwoRecords

/-! # Correctness of the two phases of the common-denominator product -/

namespace RelativizedClasses

open Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem polynomialProductSource_read {q : ℕ} (p r : GaussianModPolynomial q) (a b : Word q)
    (second : Bool) (slot : Fin (gaussianCoefficientCapacity q + 2 ^ q)) :
    (polynomialProductSource q).contents
      (carryInputs (polynomialWithDenominatorBits p a) (polynomialWithDenominatorBits r b)) 0
      (second.toNat * (gaussianCoefficientCapacity q + 2 ^ q) + slot.val) =
      if second then polynomialWithDenominatorBits r b slot else polynomialWithDenominatorBits
        p a slot := by
  cases second
  · simpa only [Bool.toNat_false, zero_mul, zero_add, Bool.false_eq_true, ite_false] using
      bitSource_carryInputs_first (polynomialWithDenominatorBits p a) (polynomialWithDenominatorBits
        r b) slot
  · simpa only [Bool.toNat_true, one_mul, ite_true] using
      bitSource_carryInputs_second (polynomialWithDenominatorBits p a)
        (polynomialWithDenominatorBits r b) slot

private theorem polynomialProductNumeratorFrame_contents {q : ℕ} (p r : GaussianModPolynomial q)
    (a b : Word q) :
    let C := gaussianConvolution q
    let F := polynomialProductNumeratorFrame q
    let args := carryInputs (polynomialWithDenominatorBits p a) (polynomialWithDenominatorBits r b)
    (∀ i : Fin (gaussianCoefficientCapacity q), F.contents args F.depth i.val =
      gaussianPolynomialBits (p * r) i) ∧
    (∀ i : Fin (2 * 2 ^ q), F.contents args F.depth (C.width + i.val) =
      carryInputs (modularBit a) (modularBit b) i) := by
  intro C F args
  let G := gaussianCoefficientCapacity q
  let n := 2 ^ q
  let source := polynomialProductSource q
  have hnum : (fun i : Fin C.literalCount => (polynomialProductNumeratorRoute q i.val).eval
      (source.contents args 0)) = carryInputs (gaussianPolynomialBits p) (gaussianPolynomialBits
        r) := by
    funext i
    simp only [polynomialProductNumeratorRoute, AddressedGate.eval, carryInputs]
    by_cases hi : i.val < G
    · rw [ite_eq_left hi, dite_eq_left hi]
      let bit : Fin (G + n) := ⟨i.val, hi.trans_le (Nat.le_add_right _ _)⟩
      have h := polynomialProductSource_read p r a b false bit
      simpa only [Bool.toNat_false, zero_mul, zero_add] using
        h.trans (polynomialWithDenominatorBits_numerator p a ⟨i.val, hi⟩)
    · rw [ite_eq_right hi, dite_eq_right hi]
      have ht : i.val < 2 * G := i.isLt
      have hbit : i.val - G < G := by omega
      let bit : Fin (G + n) := ⟨i.val - G, hbit.trans_le (Nat.le_add_right _ _)⟩
      have haddr : i.val + n = 1 * (G + n) + bit.val := by change _ = _ + (i.val - G); omega
      rw [haddr]
      have h := polynomialProductSource_read p r a b true bit
      exact h.trans (polynomialWithDenominatorBits_numerator r b ⟨i.val - G, hbit⟩)
  have hden : (fun i : Fin (2 * n) => (polynomialProductDenominatorRoute q i.val).eval
      (source.contents args 0)) = carryInputs (modularBit a) (modularBit b) := by
    funext i
    simp only [polynomialProductDenominatorRoute, AddressedGate.eval, carryInputs]
    by_cases hi : i.val < n
    · rw [ite_eq_left hi, dite_eq_left hi]
      let bit : Fin (G + n) := ⟨G + i.val, Nat.add_lt_add_left hi G⟩
      have h := polynomialProductSource_read p r a b false bit
      simpa only [Bool.toNat_false, zero_mul, zero_add] using
        h.trans (polynomialDenominatorBits_read p a ⟨i.val, hi⟩)
    · rw [ite_eq_right hi, dite_eq_right hi]
      have ht : i.val < 2 * n := i.isLt
      have hsmall : i.val - n < n := by omega
      let bit : Fin (G + n) := ⟨G + (i.val - n), Nat.add_lt_add_left hsmall G⟩
      have haddr : 2 * G + i.val = 1 * (G + n) + bit.val := by
        change _ = _ + (G + (i.val - n))
        omega
      rw [haddr]
      have h := polynomialProductSource_read p r a b true bit
      exact h.trans (polynomialDenominatorBits_read r b ⟨i.val - n, hsmall⟩)
  have run := source.routeCarryAlong_contents C (2 * n) (polynomialProductNumeratorRoute q)
    (polynomialProductDenominatorRoute q) args
  change F.contents args F.depth = _ at run
  rw [run, hnum, hden]
  constructor
  · intro i
    rw [C.carryAlong_core _ _ (i.isLt.trans_le C.resultCount_le), ← C.eval_eq_contents]
    exact gaussianConvolution_eval p r i
  · intro i
    exact C.carryAlong_retained _ _ le_rfl i

private theorem polyProductDenominator_contents {q : ℕ}
    (p r : GaussianModPolynomial q) (a b : Word q) :
    let P := productSchedule q
    let S := polynomialProductDenominatorFrame q
    let args := carryInputs (polynomialWithDenominatorBits p a) (polynomialWithDenominatorBits r b)
    (∀ i : Fin (2 ^ q), S.contents args S.depth i.val = modularBit (a * b) i) ∧
    (∀ i : Fin (gaussianCoefficientCapacity q), S.contents args S.depth (P.width + i.val) =
      gaussianPolynomialBits (p * r) i) := by
  intro P S args
  let F := polynomialProductNumeratorFrame q
  let C := gaussianConvolution q
  obtain ⟨hnum, hden⟩ := polynomialProductNumeratorFrame_contents p r a b
  have run := F.routeCarryAlong_contents P (gaussianCoefficientCapacity q)
    (fun wire => .copy (C.width + wire)) AddressedGate.copy args
  change S.contents args S.depth = _ at run
  rw [run, show (fun i : Fin (2 * 2 ^ q) => (AddressedGate.copy (C.width + i.val)).eval
      (F.contents args F.depth)) = carryInputs (modularBit a) (modularBit b) from funext hden,
    show (fun i : Fin (gaussianCoefficientCapacity q) => (AddressedGate.copy i.val).eval
      (F.contents args F.depth)) = gaussianPolynomialBits (p * r) from funext hnum]
  constructor
  · intro i
    rw [P.carryAlong_core _ _ (i.isLt.trans_le P.resultCount_le), ← P.eval_eq_contents]
    exact productSchedule_eval a b i
  · intro i
    exact P.carryAlong_retained _ _ le_rfl i

/-- The circuit performs both multiplications on their exact modular inputs. -/
theorem polynomialWithDenominatorProduct_eval {q : ℕ}
    (p r : GaussianModPolynomial q) (a b : Word q) (i : Fin (gaussianCoefficientCapacity q
      + 2 ^ q)) :
    (polynomialWithDenominatorProduct q).circuit.eval
      (carryInputs (polynomialWithDenominatorBits p a) (polynomialWithDenominatorBits r b)) i =
      polynomialWithDenominatorBits (p * r) (a * b) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  obtain ⟨hden, hnum⟩ := polyProductDenominator_contents p r a b
  simp only [polynomialProductOutputRoute, polynomialWithDenominatorBits]
  by_cases h : i.val < gaussianCoefficientCapacity q
  · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
    exact hnum ⟨i.val, h⟩
  · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
    exact hden ⟨i.val - gaussianCoefficientCapacity q, by have h' := i.isLt; omega⟩

end RelativizedClasses
