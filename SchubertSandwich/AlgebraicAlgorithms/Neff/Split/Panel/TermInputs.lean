import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionPowerSched
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.PolynomialInverse
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.ScaledPolynomialProductArm
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.BitSourcePair

/-! # The coefficient, side power, and index denominator of one Taylor term -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev W (q : ℕ) := scaledPolynomialRecordWidth q
private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- The reciprocal of a positive integer has real numerator e and denominator e². -/
def positiveIndexReciprocalBit (q e wire : ℕ) : Bool :=
  let n := 2 ^ q
  let bit := wire % n
  if wire / n = 0 then e.testBit bit
  else if wire / n = 2 then (e * e).testBit bit
  else false

private theorem positiveIndexReciprocalBit_eq {q e : ℕ} (he : 0 < e) (i : Fin (F q)) :
    positiveIndexReciprocalBit q e i.val =
      gaussianFractionRecordBits ((GaussianFraction.ofInt (e : ℤ) 0).inv) i := by
  obtain ⟨row, bit, eq⟩ := exists_block_address i
  have hi : i = ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩ := Fin.ext eq
  have hr : (GaussianFraction.ofInt (e : ℤ) 0).squaredNumeratorNorm = e * e := by
    simp [GaussianFraction.ofInt, GaussianFraction.squaredNumeratorNorm, pow_two]
  have hpos : 0 < (GaussianFraction.ofInt (e : ℤ) 0).squaredNumeratorNorm :=
    hr ▸ Nat.mul_pos he he
  rw [hi, gaussianFractionRecordBits_at]
  simp only [positiveIndexReciprocalBit, block_address_div row bit, block_address_mod row bit,
    GaussianFraction.inv, dite_eq_left hpos]
  by_cases h₀ : row.val = 0
  · rw [ite_eq_left h₀, h₀]
    change e.testBit bit.val = modularBit (((e : ℤ) * 1 : ℤ) : Word q) bit
    rw [Int.mul_one, Int.cast_natCast, modularBit_natCast]
  · rw [ite_eq_right h₀]
    by_cases h₂ : row.val = 2
    · rw [ite_eq_left h₂, h₂]
      change (e * e).testBit bit.val = modularBit (((GaussianFraction.ofInt (e : ℤ)
        0).squaredNumeratorNorm : ℤ) : Word q) bit
      rw [hr, Int.cast_natCast, modularBit_natCast]
    · have h₁ : row.val = 1 := by have hh := row.isLt; omega
      rw [ite_eq_right h₂, h₁]
      change false = modularBit (((-0 : ℤ) * 1 : ℤ) : Word q) bit
      simp [modularBit]

/-- The panel word contains the jet and the finite complex displacement. -/
noncomputable def panelTermInputs {q : ℕ} (p : GaussianScaledPolynomial) (step : GaussianFraction) :
    Fin (W q + F q) → Bool :=
  (bitSource (W q)).carryInputs (scaledPolynomialRecordBits p) (gaussianFractionRecordBits step)

/-- Compute the side displacement power while retaining the jet's coefficient record. -/
abbrev panelTermPowerFrame (q depth order : ℕ) : LayerSchedule :=
  let B := gaussianFractionPowerSchedule q depth (order + 1)
  (bitSource (W q + F q)).routeInto (B.carryAlong (W q))
    (B.carryRoute (fun j => .copy (W q + j)) AddressedGate.copy)

/-- The index reciprocal occupies the right half of the fraction product input. -/
def panelIndexInverseRoute (q order wire : ℕ) : AddressedGate :=
  if wire < F q then .copy wire
  else .constant (positiveIndexReciprocalBit q (order + 1) (wire - F q))

/-- Multiply the power by e⁻¹ and keep the polynomial coefficient register. -/
abbrev panelTermIntegralFrame (q depth order : ℕ) : LayerSchedule :=
  let B := gaussianFractionPowerSchedule q depth (order + 1)
  let M := gaussianFractionSchedule q .mul
  (panelTermPowerFrame q depth order).routeInto (M.carryAlong (W q))
    (M.carryRoute (panelIndexInverseRoute q order) (fun j => .copy (B.width + j)))

/-- The jet coefficient is addressed by its degree in the retained record. -/
def panelTermMultiplyRoute (q order wire : ℕ) : AddressedGate :=
  if wire < F q then
    match polynomialCoefficientRoute q order wire with
    | .copy i => .copy ((gaussianFractionSchedule q .mul).width + i)
    | _ => .constant false
  else .copy (wire - F q)

/-- The exact integral term is the coefficient times the scaled side power. -/
abbrev panelTermSchedule (q depth order : ℕ) : LayerSchedule :=
  (panelTermIntegralFrame q depth order).routeInto (gaussianFractionSchedule q .mul)
    (panelTermMultiplyRoute q order)

private theorem panelTermPowerFrame_read {q depth order : ℕ} (hq : 3 ≤ 2 ^ q)
    (h : order + 1 ≤ 2 ^ depth) (p : GaussianScaledPolynomial) (x : GaussianFraction) :
    let P := panelTermPowerFrame q depth order
    let B := gaussianFractionPowerSchedule q depth (order + 1)
    let input := panelTermInputs p x
    (∀ i : Fin (F q), P.contents input P.depth i.val = gaussianFractionRecordBits (x.pow
      (order + 1)) i) ∧
      (∀ i : Fin (W q), P.contents input P.depth (B.width + i.val) = scaledPolynomialRecordBits
        p i) := by
  intro P B input
  let A := bitSource (W q + F q)
  let X := scaledPolynomialRecordBits (q := q) p
  let Y := gaussianFractionRecordBits (q := q) x
  have load : (fun i : Fin B.literalCount => (AddressedGate.copy (W q + i.val)).eval (A.contents
    input 0)) = Y :=
    funext (bitSource_append_second X Y)
  have keep : (fun i : Fin (W q) => (AddressedGate.copy i.val).eval (A.contents input 0)) = X :=
    funext (bitSource_append_first X Y)
  rw [LayerSchedule.routeCarryAlong_contents, load, keep]
  constructor
  · intro i
    rw [B.carryAlong_core _ _ (i.isLt.trans_le B.resultCount_le), ← B.eval_eq_contents]
    exact gaussianFractionPowerSchedule_eval hq h x i
  · intro i
    exact B.carryAlong_retained Y X le_rfl i

private theorem panelTermIntegralFrame_read {q depth order : ℕ} (hq : 3 ≤ 2 ^ q)
    (h : order + 1 ≤ 2 ^ depth) (p : GaussianScaledPolynomial) (x : GaussianFraction) :
    let I := panelTermIntegralFrame q depth order
    let M := gaussianFractionSchedule q .mul
    let input := panelTermInputs p x
    let y := (GaussianFraction.ofInt (order + 1 : ℤ) 0).inv
    (∀ i : Fin (F q), I.contents input I.depth i.val = gaussianFractionRecordBits ((x.pow
      (order + 1)).mul y) i) ∧
      (∀ i : Fin (W q), I.contents input I.depth (M.width + i.val) = scaledPolynomialRecordBits
        p i) := by
  intro I M input y
  let P := panelTermPowerFrame q depth order
  let B := gaussianFractionPowerSchedule q depth (order + 1)
  let u := x.pow (order + 1)
  obtain ⟨read, keep⟩ := panelTermPowerFrame_read hq h p x
  have pack : (fun i : Fin M.literalCount => (panelIndexInverseRoute q order i.val).eval
      (P.contents input P.depth)) = binaryBitInputs (gaussianFractionLiteralCount q .mul)
        (gaussianFractionRecordBits u) (gaussianFractionRecordBits y) := by
    funext i
    have hi2 : i.val < 2 * (3 * 2 ^ q) := (i.cast (gaussianFractionLiteralCount q .mul)).isLt
    have hF : F q = 3 * 2 ^ q := rfl
    simp only [panelIndexInverseRoute, binaryBitInputs, carryInputs, Fin.val_cast]
    by_cases hsmall : i.val < F q
    · rw [ite_eq_left hsmall, dite_eq_left hsmall, AddressedGate.eval]
      exact read ⟨i.val, hsmall⟩
    · rw [ite_eq_right hsmall, dite_eq_right hsmall, AddressedGate.eval]
      let j : Fin (F q) := ⟨i.val - F q, by omega⟩
      have e := positiveIndexReciprocalBit_eq (q := q) (e := order + 1) (by omega) j
      simpa only [Nat.cast_add, Nat.cast_one] using e
  have retained : (fun i : Fin (W q) => (AddressedGate.copy (B.width + i.val)).eval
      (P.contents input P.depth)) = scaledPolynomialRecordBits p := funext keep
  rw [LayerSchedule.routeCarryAlong_contents, pack, retained]
  constructor
  · intro i
    rw [M.carryAlong_core _ _ (i.isLt.trans_le M.resultCount_le), ← M.eval_eq_contents]
    exact gaussianFractionRecord_eval hq .mul u y (fun e => by cases e) i
  · intro i
    exact M.carryAlong_retained _ _ le_rfl i

private theorem panelTermCoefficient_load {q : ℕ} (p : GaussianScaledPolynomial)
    (k : Fin (2 ^ q)) {offset : ℕ} (read : ℕ → Bool)
    (h : ∀ j : Fin (W q), read (offset + j.val) = scaledPolynomialRecordBits p j)
    (i : Fin (F q)) :
    (match polynomialCoefficientRoute q k.val i.val with
      | .copy j => AddressedGate.copy (offset + j)
      | _ => .constant false).eval read =
        gaussianFractionRecordBits (p.readCoeff k.val) i := by
  let pbits := scaledPolynomialRecordBits (q := q) p
  let A := bitSource (W q)
  obtain ⟨slot, bit, he⟩ := exists_block_address i
  have ediv : i.val / (2 ^ q) = slot.val := he ▸ block_address_div slot bit
  have emod : i.val % (2 ^ q) = bit.val := he ▸ block_address_mod slot bit
  let n := 2 ^ q
  have e :
      ∃ j : Fin (W q), polynomialCoefficientRoute q k.val i.val = .copy j.val := by
    dsimp only [polynomialCoefficientRoute]
    rw [ediv, emod]
    by_cases h₀ : slot.val = 0
    · rw [ite_eq_left h₀]
      let j : Fin (W q) := ⟨gaussianCoefficientAddress q false k.val bit.val,
        (gaussianCoefficientAddress_lt false k bit).trans_le (Nat.le_add_right _ _)⟩
      exact ⟨j, by simp [j, gaussianCoefficientAddress]⟩
    · rw [ite_eq_right h₀]
      by_cases h₁ : slot.val = 1
      · rw [ite_eq_left h₁]
        let j : Fin (W q) := ⟨gaussianCoefficientAddress q true k.val bit.val,
          (gaussianCoefficientAddress_lt true k bit).trans_le (Nat.le_add_right _ _)⟩
        exact ⟨j, by simp [j, gaussianCoefficientAddress, Nat.add_mul, Nat.add_assoc]⟩
      · rw [ite_eq_right h₁]
        exact ⟨⟨gaussianCoefficientCapacity q + bit.val, Nat.add_lt_add_left bit.isLt _⟩, rfl⟩
  obtain ⟨j, hj⟩ := e
  rw [hj, AddressedGate.eval]
  have run := gaussianPolynomialCoefficient_bits p k i
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    hj, AddressedGate.eval] at run
  change A.contents pbits 0 j.val = _ at run
  exact (h j).trans ((bitSource_contents pbits j).symm.trans run)

/-- The independently evaluated term contributes its exact fraction to the contour sum. -/
theorem panelTermSchedule_eval {q depth order : ℕ} (hq : 3 ≤ 2 ^ q)
    (h : order + 1 ≤ 2 ^ depth) (hk : order < 2 ^ q)
    (p : GaussianScaledPolynomial) (x : GaussianFraction) (i : Fin (F q)) :
    let y := (GaussianFraction.ofInt (order + 1 : ℤ) 0).inv
    (panelTermSchedule q depth order).circuit.eval (panelTermInputs p x) i =
      gaussianFractionRecordBits ((p.readCoeff order).mul ((x.pow (order + 1)).mul y)) i := by
  intro y
  let S := panelTermIntegralFrame q depth order
  let M := gaussianFractionSchedule q .mul
  let input := panelTermInputs (q := q) p x
  let z := (x.pow (order + 1)).mul y
  let c := p.readCoeff order
  obtain ⟨read, keep⟩ := panelTermIntegralFrame_read hq h p x
  have load : (fun j : Fin M.literalCount => (panelTermMultiplyRoute q order j.val).eval
      (S.contents input S.depth)) = binaryBitInputs (gaussianFractionLiteralCount q .mul)
        (gaussianFractionRecordBits c) (gaussianFractionRecordBits z) := by
    funext j
    have hj2 : j.val < 2 * (3 * 2 ^ q) := (j.cast (gaussianFractionLiteralCount q .mul)).isLt
    have hF : F q = 3 * 2 ^ q := rfl
    simp only [panelTermMultiplyRoute, binaryBitInputs, carryInputs, Fin.val_cast]
    by_cases hs : j.val < F q
    · rw [ite_eq_left hs, dite_eq_left hs]
      exact panelTermCoefficient_load p ⟨order, hk⟩ (S.contents input S.depth) keep ⟨j.val, hs⟩
    · rw [ite_eq_right hs, dite_eq_right hs, AddressedGate.eval]
      exact read ⟨j.val - F q, by omega⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change M.contents _ M.depth i.val = _
  rw [load, ← M.eval_eq_contents]
  exact gaussianFractionRecord_eval hq .mul c z (fun e => by cases e) i

/-- The term's power, multiplied reciprocal, and jet coordinate have compact addresses. -/
theorem panelTermDirectory {q depth order : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn depth)
    (hk : DirectoryNat order) :
    LayerDirectory (fun x => panelTermSchedule (q x) (depth x) (order x)) := by
  let n := DirectoryNat.twoPow hq
  let c := DirectoryNat.constant
  let W := ((c 2).mul (n.mul n)).add n
  let F := (c 3).mul n
  let e := hk.add (c 1)
  let B := gaussianFractionPowerDirectory hq ht e
  let M := gaussianFractionDirectory hq .mul
  have P : LayerDirectory (fun x => panelTermPowerFrame (q x) (depth x) (order x)) := by
    apply (LayerDirectory.source (W.add F)).routeCarryAlong B W
    · intro shape layer wire hf _ hw
      exact .copy ((W.comp hf).add hw)
    · intro shape layer wire hf _ hw
      exact .copy hw
  have I : LayerDirectory (fun x => panelTermIntegralFrame (q x) (depth x) (order x)) := by
    apply P.routeCarryAlong M W
    · intro shape layer wire hf _ hw
      let w := n.comp hf
      let f := F.comp hf
      let j := hw.sub f
      let slot := j.div w
      let bit := j.mod w
      let E := e.comp hf
      let V := DirectoryGate.branch (slot.eq (c 0)) (.test (E.testBit bit))
          (.branch (slot.eq (c 2)) (.test ((E.mul E).testBit bit)) (DirectoryGate.constant false))
      have hV : DirectoryGate (fun x => AddressedGate.constant (positiveIndexReciprocalBit
        (q (shape x))
          (order (shape x) + 1) (wire x - 3 * 2 ^ q (shape x)))) := by
        apply V.equal
        intro x
        by_cases h1 : (wire x - 3 * 2 ^ q (shape x)) / 2 ^ q (shape x) = 0 <;>
          by_cases h2 : (wire x - 3 * 2 ^ q (shape x)) / 2 ^ q (shape x) = 2 <;>
          simp [positiveIndexReciprocalBit, h1, h2]
      exact .branch (hw.lt f) (.copy hw) hV
    · intro shape layer wire hf _ hw
      exact .copy ((B.width.comp hf).add hw)
  apply I.routeInto M
  intro shape layer wire hf _ hw
  let f := F.comp hf
  let w := n.comp hf
  let W := (M.width.comp hf)
  let slot := hw.div w
  let bit := hw.mod w
  let K := hk.comp hf
  let g := (c 2).mul (w.mul w)
  let G := DirectoryGate.branch (hw.lt f)
    (.branch (slot.eq (c 0)) (.copy (W.add ((K.mul w).add bit)))
      (.branch (slot.eq (c 1)) (.copy (W.add (((w.add K).mul w).add bit)))
        (.copy (W.add (g.add bit))))) (.copy (hw.sub f))
  apply G.equal
  intro s
  dsimp only [panelTermMultiplyRoute, polynomialCoefficientRoute]
  split <;> try rfl
  split <;> try rfl
  split <;> rfl

end RelativizedClasses