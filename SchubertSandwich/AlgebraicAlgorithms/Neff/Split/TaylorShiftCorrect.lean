import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TaylorShiftLoad

/-! # Exact field and address interpretation of the Taylor input frame -/

namespace RelativizedClasses

open Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private abbrev shiftSource (q : ℕ) : LayerSchedule :=
  bitSource (gaussianCoefficientCapacity q + 2 ^ q + 3 * 2 ^ q)

private noncomputable abbrev modularNumerator (p : GaussianScaledPolynomial) (q : ℕ) :=
  p.numerator.map (gaussianWordReduction q)

private theorem shiftSource_readPolynomial {q : ℕ} (p : GaussianScaledPolynomial)
    (a : GaussianFraction)
    (bit : Fin (gaussianCoefficientCapacity q + 2 ^ q)) :
    (shiftSource q).contents (taylorShiftInputs p a) 0 bit.val =
      polynomialWithDenominatorBits (modularNumerator p q) p.denominator bit := by
  let n := 2 ^ q
  let W := gaussianCoefficientCapacity q + n
  let S := bitSource W
  let k : Fin (W + 3 * n) := bit.castLE (Nat.le_add_right _ _)
  change (shiftSource q).contents (taylorShiftInputs p a) 0 k.val = _
  rw [bitSource_contents]
  change (if h : bit.val < W then S.contents
    (polynomialWithDenominatorBits (modularNumerator p q) p.denominator) 0 bit.val else
      gaussianFractionRecordBits a ⟨bit.val - W, by have hi := bit.isLt; omega⟩) = _
  rw [dite_eq_left bit.isLt, bitSource_contents _ bit]

private theorem shiftSource_readCenter {q : ℕ} (p : GaussianScaledPolynomial) (a : GaussianFraction)
    (row : Fin 3) (bit : Fin (2 ^ q)) :
    (shiftSource q).contents (taylorShiftInputs p a) 0
      (gaussianCoefficientCapacity q + 2 ^ q + (row.val * 2 ^ q + bit.val)) =
        modularBit (gaussianFractionInputWord a (GaussianFraction.ofInt 0 0) row.val : Word
          q) bit := by
  let n := 2 ^ q
  let W := gaussianCoefficientCapacity q + n
  let S := bitSource W
  let j : Fin (3 * n) := ⟨row.val * n + bit.val, block_address_lt row bit⟩
  let k : Fin (W + 3 * n) := ⟨W + j.val, Nat.add_lt_add_left j.isLt W⟩
  change (shiftSource q).contents (taylorShiftInputs p a) 0 k.val = _
  rw [bitSource_contents]
  change (if h : W + j.val < W then S.contents
    (polynomialWithDenominatorBits (modularNumerator p q) p.denominator) 0 (W + j.val) else
      gaussianFractionRecordBits a ⟨W + j.val - W, by omega⟩) = _
  rw [dite_eq_right (by omega)]
  have h : (⟨W + j.val - W, by omega⟩ : Fin (3 * n)) = j :=
    Fin.ext (Nat.add_sub_cancel_left _ _)
  rw [h]
  exact gaussianFractionRecordBits_at a row bit

private theorem shiftSource_readDenominator {q : ℕ} (p : GaussianScaledPolynomial)
    (a : GaussianFraction)
    (bit : Fin (2 ^ q)) :
    (shiftSource q).contents (taylorShiftInputs p a) 0
      (gaussianCoefficientCapacity q + 2 ^ q + (2 * 2 ^ q + bit.val)) =
        modularBit (a.denominator : Word q) bit := by
  have h := shiftSource_readCenter p a 2 bit
  change (shiftSource q).contents (taylorShiftInputs p a) 0
      (gaussianCoefficientCapacity q + 2 ^ q + (2 * 2 ^ q + bit.val)) =
        modularBit ((a.denominator : ℤ) : Word q) bit at h
  rw [Int.cast_natCast] at h
  exact h

private noncomputable abbrev shiftLinear (q : ℕ) (a : GaussianFraction) :=
  taylorLinearBasis (q := q) a.denominator (gaussianWordReduction q ⟨a.real, a.imag⟩)

private theorem shiftLinear_component {q : ℕ} (a : GaussianFraction) (imag : Bool) (j : ℕ) :
    PolynomialSystems.QuadraticComponents.component imag ((shiftLinear q a).coeff j) =
      (if j = 0 then
        if imag then (a.imag : Word q) else (a.real : Word q)
      else if j = 1 ∧ imag = false then (a.denominator : Word q) else 0) := by
  unfold shiftLinear taylorLinearBasis
  simp only [coeff_add, coeff_C_mul, coeff_X, coeff_C]
  by_cases hzero : j = 0
  · subst j
    cases imag <;> simp [PolynomialSystems.QuadraticComponents.component]
  · by_cases hone : j = 1
    · subst j
      cases imag <;> simp [PolynomialSystems.QuadraticComponents.component]
    · have ho : ¬ (1 : ℕ) = j := Ne.symm hone
      cases imag <;> simp [hzero, hone, ho, PolynomialSystems.QuadraticComponents.component]

private theorem taylorShiftBasisRoute_linear {q : ℕ} (p : GaussianScaledPolynomial)
    (a : GaussianFraction)
    (i : Fin (gaussianCoefficientCapacity q)) :
    (taylorShiftBasisRoute q 0 i.val).eval ((shiftSource q).contents (taylorShiftInputs p a) 0) =
      gaussianPolynomialBits (shiftLinear q a) i := by
  obtain ⟨im, j, b, he⟩ := exists_gaussianCoefficientAddress i
  let k : Fin (gaussianCoefficientCapacity q) :=
    ⟨gaussianCoefficientAddress q im j.val b.val, gaussianCoefficientAddress_lt im j b⟩
  have hk : i = k := Fin.ext he
  subst i
  obtain ⟨hIm, hj, hb⟩ := gaussianCoeffAddress_decode im j b
  have ha : gaussianCoefficientAddress q im j.val b.val < 2 ^ q * 2 ^ q ↔ im = false := by
    calc
      _ ↔ decide (2 ^ q * 2 ^ q ≤ gaussianCoefficientAddress q im j.val b.val) = false := by simp
      _ ↔ _ := by rw [hIm]
  change (taylorShiftBasisRoute q 0 (gaussianCoefficientAddress q im j.val b.val)).eval _ =
    gaussianPolynomialBits (shiftLinear q a) ⟨_, gaussianCoefficientAddress_lt im j b⟩
  rw [gaussianPolynomialBits_component, shiftLinear_component]
  simp only [taylorShiftBasisRoute, hj, hb, ha, ite_true]
  have hsel : (if 2 ^ q * 2 ^ q ≤ gaussianCoefficientAddress q im j.val b.val then 1 else 0 : ℕ)
    = im.toNat := by
    cases im with
    | false =>
      have h : ¬ 2 ^ q * 2 ^ q ≤ gaussianCoefficientAddress q false j.val b.val := by
        change ¬ 2 ^ q * 2 ^ q ≤ k.val
        exact not_le.mpr (ha.mpr rfl)
      simp [h]
    | true =>
      have h : 2 ^ q * 2 ^ q ≤ gaussianCoefficientAddress q true j.val b.val := by
        apply le_of_not_gt
        intro he
        have hbad : true = false := ha.mp he
        cases hbad
      simp [h]
  rw [hsel]
  by_cases hz : j.val = 0
  · rw [ite_eq_left hz, ite_eq_left hz, AddressedGate.eval]
    cases im
    · exact shiftSource_readCenter p a 0 b
    · exact shiftSource_readCenter p a 1 b
  · rw [ite_eq_right hz, ite_eq_right hz]
    by_cases h : j.val = 1 ∧ im = false
    · rw [ite_eq_left h, ite_eq_left h, AddressedGate.eval]
      exact shiftSource_readDenominator p a b
    · simp [h, AddressedGate.eval, modularBit]

private theorem taylorShiftBasisRoute_original {q : ℕ} (p : GaussianScaledPolynomial)
    (a : GaussianFraction)
    (i : Fin (gaussianCoefficientCapacity q)) :
    (taylorShiftBasisRoute q 2 i.val).eval ((shiftSource q).contents (taylorShiftInputs p a) 0) =
      gaussianPolynomialBits (modularNumerator p q) i := by
  change (shiftSource q).contents (taylorShiftInputs p a) 0 i.val = _
  exact (shiftSource_readPolynomial p a (i.castLE (Nat.le_add_right _ _))).trans
    (polynomialWithDenominatorBits_numerator _ _ i)

private theorem taylorShiftBasisRoute_denominator {q : ℕ} (p : GaussianScaledPolynomial)
    (a : GaussianFraction)
    (i : Fin (gaussianCoefficientCapacity q)) :
    (taylorShiftBasisRoute q 1 i.val).eval ((shiftSource q).contents (taylorShiftInputs p a) 0) =
      gaussianPolynomialBits (taylorDenominatorBasis (a.denominator : Word q)) i := by
  obtain ⟨im, j, b, he⟩ := exists_gaussianCoefficientAddress i
  let n := 2 ^ q
  let k : Fin (gaussianCoefficientCapacity q) :=
    ⟨gaussianCoefficientAddress q im j.val b.val, gaussianCoefficientAddress_lt im j b⟩
  have hk : i = k := Fin.ext he
  subst i
  have hfirst : k.val < n ↔ im = false ∧ j.val = 0 := by
    cases im
    · change (0 * (n * n) + (j.val * n + b.val) < n) ↔ false = false ∧ j.val = 0
      simp only [zero_mul, zero_add, true_and]
      constructor
      · intro h
        by_contra hz
        have hl := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hz)
        omega
      · intro h
        rw [h, zero_mul, zero_add]
        exact b.isLt
    · change (1 * (n * n) + (j.val * n + b.val) < n) ↔ true = false ∧ j.val = 0
      have hnn : n ≤ n * n := Nat.le_mul_of_pos_left n (show 0 < n from Nat.two_pow_pos q)
      simp only [one_mul, Bool.true_eq_false, false_and, iff_false]
      omega
  have hm : k.val % n = b.val := (gaussianCoeffAddress_decode im j b).2.2
  change (taylorShiftBasisRoute q 1 (gaussianCoefficientAddress q im j.val b.val)).eval _ =
    gaussianPolynomialBits (taylorDenominatorBasis (a.denominator : Word q))
      ⟨_, gaussianCoefficientAddress_lt im j b⟩
  rw [gaussianPolynomialBits_component, taylorDenominatorBasis, coeff_C]
  simp only [taylorShiftBasisRoute, Nat.one_ne_zero, ite_false, ite_true, show
    gaussianCoefficientAddress q im j.val b.val % (2 ^ q) = b.val from hm,
    show gaussianCoefficientAddress q im j.val b.val < 2 ^ q ↔ _ from hfirst]
  by_cases h : im = false ∧ j.val = 0
  · obtain ⟨hIm, hj⟩ := h
    simp only [hIm, hj, and_self, ite_true, AddressedGate.eval,
      PolynomialSystems.QuadraticComponents.component_false,
      QuadraticAlgebra.algebraMap_re]
    exact shiftSource_readDenominator p a b
  · rw [ite_eq_right h, AddressedGate.eval]
    cases im with
    | false =>
      have hj : j.val ≠ 0 := fun hj => h ⟨rfl, hj⟩
      simp [hj, PolynomialSystems.QuadraticComponents.component, modularBit]
    | true =>
      by_cases hj : j.val = 0 <;>
        simp [hj, PolynomialSystems.QuadraticComponents.component, modularBit]

private theorem taylorShiftLoad_correct {q degree : ℕ}
    (p : GaussianScaledPolynomial) (a : GaussianFraction) :
    (fun i : Fin (weightedRationalPower q degree).literalCount =>
      (taylorShiftLoad q i.val).eval ((shiftSource q).contents (taylorShiftInputs p a) 0)) =
      weightedRationalPowerInputs (shiftLinear q a) (modularNumerator p q) p.denominator
        a.denominator := by
  funext i
  let n := 2 ^ q
  let G := gaussianCoefficientCapacity q
  let P := modularNumerator p q
  let L := shiftLinear q a
  let D := taylorDenominatorBasis (a.denominator : Word q)
  let T := taylorPowerSource q
  have hi : i.val < 3 * G + 2 * n := i.isLt
  change (taylorShiftLoad q i.val).eval _ =
    (if h : i.val < 3 * G then T.contents (taylorPowerInputs L D P) 0 i.val
    else carryInputs (modularBit (p.denominator : Word q)) (modularBit (a.denominator : Word q))
      ⟨i.val - 3 * G, by omega⟩)
  by_cases h : i.val < 3 * G
  · rw [taylorShiftLoad, ite_eq_left h, dite_eq_left h]
    let k : Fin (3 * G) := ⟨i.val, h⟩
    obtain ⟨slot, b, he⟩ := exists_block_address k
    have hd : i.val / G = slot.val := he ▸ block_address_div slot b
    have hm : i.val % G = b.val := he ▸ block_address_mod slot b
    change (taylorShiftBasisRoute q (i.val / G) (i.val % G)).eval _ = _
    rw [hd, hm]
    have hread := taylorPowerSource_read L D P slot b
    change T.contents (taylorPowerInputs L D P) 0 (slot.val * G + b.val) = _ at hread
    rw [← he] at hread
    change T.contents (taylorPowerInputs L D P) 0 i.val = _ at hread
    rw [hread]
    have hs : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 := by have hs := slot.isLt; omega
    rcases hs with hs | hs | hs
    · rw [hs]
      simp only [taylorPowerInputPolynomials, hs, ite_true]
      exact taylorShiftBasisRoute_linear p a b
    · rw [hs]
      simp only [taylorPowerInputPolynomials, hs, Nat.one_ne_zero, ite_false, ite_true]
      exact taylorShiftBasisRoute_denominator p a b
    · rw [hs]
      simp only [taylorPowerInputPolynomials, hs, Nat.reduceEqDiff, ite_false]
      exact taylorShiftBasisRoute_original p a b
  · rw [taylorShiftLoad, ite_eq_right h, dite_eq_right h, carryInputs]
    let j := i.val - 3 * G
    by_cases ha : j < n
    · have hj : i.val - 3 * G < 2 ^ q := ha
      rw [ite_eq_left hj, dite_eq_left hj, AddressedGate.eval]
      let b : Fin n := ⟨j, ha⟩
      exact (shiftSource_readPolynomial p a ⟨G + b.val, Nat.add_lt_add_left b.isLt _⟩).trans
        (polynomialDenominatorBits_read P p.denominator b)
    · have hj : ¬ i.val - 3 * G < 2 ^ q := ha
      rw [ite_eq_right hj, dite_eq_right hj, AddressedGate.eval]
      let b : Fin n := ⟨j - n, by omega⟩
      exact shiftSource_readDenominator p a b

/-- The complete translated record includes the exact unreduced denominator word. -/
theorem taylorShiftSchedule_eval {q degree : ℕ} (hq : 2 ≤ q) (hd : degree < taylorBankHalf q)
    (p : GaussianScaledPolynomial) (a : GaussianFraction) (hp : p.numerator.natDegree ≤ degree)
    (i : Fin (gaussianCoefficientCapacity q + 2 ^ q)) :
    let f := p.taylorCommonDenominator a degree
    (taylorShiftSchedule q degree).circuit.eval (taylorShiftInputs p a) i =
      polynomialWithDenominatorBits (modularNumerator f q) f.denominator i := by
  intro f
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, taylorShiftLoad_correct,
    ← LayerSchedule.eval_eq_contents]
  exact taylorCommonDenominatorSchedule_eval hq hd p a hp i

end RelativizedClasses
