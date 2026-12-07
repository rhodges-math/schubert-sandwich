import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.MachinFraction
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.ScaledPowerDenominator
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.LiteralDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionTerms

/-! # One exact Machin series term as three fixed-size words -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A spare slot retains unit denominator. -/
def machinTermExponent (terms j : ℕ) : ℕ := if j < terms then 2 * j + 1 else 0

/-- Multiply the base power by the odd arctangent divisor. -/
def machinTermDenominatorLoad (q base terms j wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  if wire < n then
    .constant ((if j < terms then 2 * j + 1 else 1 : ℕ).testBit wire)
  else .constant (base.testBit (wire - n))

/-- Compute the denominator without any input data. -/
abbrev machinTermDenominatorSchedule (q base terms j : ℕ) : LayerSchedule :=
  (bitSource 0).routeInto (scaledPowerDenominator q (machinTermExponent terms j))
    (machinTermDenominatorLoad q base terms j)

/-- Gather the signed real numerator, the zero imaginary numerator, and the denominator. -/
def machinTermOutputRoute (q : ℕ) (weight : ℤ) (terms j wire : ℕ) : AddressedGate :=
  let k := wire / (2 ^ q)
  let i := wire % (2 ^ q)
  if k = 0 then .constant (if j < terms then
    signedLiteralBit (if Even j then weight else -weight) i else false)
  else if k = 2 then .copy i else .constant false

/-- Every slot emits one complete fraction record, in the shared field order. -/
abbrev machinTermSchedule (q base : ℕ) (weight : ℤ) (terms j : ℕ) : LayerSchedule :=
  (machinTermDenominatorSchedule q base terms j).routeInto (bitSource (3 * 2 ^ q))
    (machinTermOutputRoute q weight terms j)

private theorem machinTermDenominatorSchedule_bit {q terms : ℕ} (hW : 2 * terms + 1 < 2 ^ q)
    (base : ℕ) (hb : 0 < base) (weight : ℤ) (j : ℕ) (input : Fin 0 → Bool) (bit : Fin (2 ^ q)) :
    let D := machinTermDenominatorSchedule q base terms j
    D.contents input D.depth bit.val = modularBit ((machinFractionTerm base hb weight terms
      j).denominator : Word q)
      bit := by
  intro D
  let e := machinTermExponent terms j
  let a := if j < terms then 2 * j + 1 else 1
  let A := scaledPowerDenominator q e
  have he : e < 2 ^ q := by
    unfold e machinTermExponent
    split
    · omega
    · exact Nat.two_pow_pos q
  have hload : (fun wire : Fin A.literalCount => (machinTermDenominatorLoad q base terms j
    wire.val).eval
      ((bitSource 0).contents input 0)) = carryInputs (modularBit (a : Word q)) (modularBit
        (base : Word q)) := by
    funext wire
    unfold machinTermDenominatorLoad carryInputs
    by_cases h : wire.val < 2 ^ q
    · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval, modularBit_natCast]
    · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval, modularBit_natCast]
  rw [LayerSchedule.routeInto_contents, hload, ← A.eval_eq_contents, scaledPowerDenominator_eval he]
  congr 1
  unfold e a machinTermExponent machinFractionTerm
  by_cases h : j < terms
  · simp [h, Nat.cast_mul, Nat.cast_pow]
  · simp [h, GaussianFraction.ofInt]

/-- All readout fields agree with the exact rational term's unreduced words. -/
theorem machinTermSchedule_contents {q terms : ℕ} (hW : 2 * terms + 1 < 2 ^ q)
    (base : ℕ) (hb : 0 < base) (weight : ℤ) (j : ℕ) (input : Fin 0 → Bool)
    (row : Fin 3) (bit : Fin (2 ^ q)) :
    let S := machinTermSchedule q base weight terms j
    S.contents input S.depth (row.val * 2 ^ q + bit.val) =
      modularBit (gaussianFractionInputWord (machinFractionTerm base hb weight terms j)
        (GaussianFraction.ofInt 0 0) row.val : Word q) bit := by
  intro S
  let i : Fin (3 * 2 ^ q) := ⟨row.val * 2 ^ q + bit.val, block_address_lt row bit⟩
  rw [LayerSchedule.routeInto_contents, show row.val * 2 ^ q + bit.val = i.val from rfl,
    bitSource_contents]
  have hd : i.val / 2 ^ q = row.val := block_address_div row bit
  have hm : i.val % 2 ^ q = bit.val := block_address_mod row bit
  simp only [machinTermOutputRoute, hd, hm]
  fin_cases row
  · change _ = modularBit ((machinFractionTerm base hb weight terms j).real : Word q) bit
    rw [ite_eq_left rfl, AddressedGate.eval]
    by_cases h : j < terms
    · rw [ite_eq_left h, ← modularBit_intCast_literal]
      congr 1
      simp only [machinFractionTerm, ite_eq_left h, neg_one_pow_eq_ite]
      split <;> simp
    · simp [machinFractionTerm, h, GaussianFraction.ofInt, modularBit]
  · change false = modularBit ((machinFractionTerm base hb weight terms j).imag : Word q) bit
    by_cases h : j < terms <;> simp [machinFractionTerm, h, GaussianFraction.ofInt, modularBit]
  · rw [ite_eq_right (by decide : (2 : ℕ) ≠ 0), ite_eq_left rfl, AddressedGate.eval]
    change _ = modularBit (((machinFractionTerm base hb weight terms j).denominator : ℤ)
      : Word q) bit
    rw [Int.cast_natCast]
    exact machinTermDenominatorSchedule_bit hW base hb weight j input bit

/-- All Machin term instructions read compact arithmetic on the given slot and bit addresses. -/
theorem machinTermDirectory {q base terms index : List Bool → ℕ} (hq : UnaryFn q)
    (hb : DirectoryNat base) (ht : DirectoryNat terms) (hj : DirectoryNat index) (weight : ℤ) :
    LayerDirectory (fun x => machinTermSchedule (q x) (base x) weight (terms x) (index x)) := by
  let c := DirectoryNat.constant
  let odd := ((c 2).mul hj).add (c 1)
  let active := hj.lt ht
  let exp := DirectoryNat.branch active odd (c 0)
  let divisor := DirectoryNat.branch active odd (c 1)
  let n := DirectoryNat.twoPow hq
  have den : LayerDirectory (fun x => machinTermDenominatorSchedule (q x) (base x) (terms x)
    (index x)) := by
    apply (LayerDirectory.source (c 0)).routeInto (scaledPowerDenominatorDirectory hq exp)
    intro shape layer wire hs _ hw
    let w := n.comp hs
    exact .branch (hw.lt w) (.test ((divisor.comp hs).testBit hw)) (.test ((hb.comp hs).testBit
      (hw.sub w)))
  apply den.routeInto (LayerDirectory.source ((c 3).mul n))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let k := hw.div w
  let b := hw.mod w
  let even : FPPred (fun x => Even (index (shape x))) :=
    ((((hj.comp hs).mod (c 2)).eq (c 0))).of_iff fun _ =>
      (even_iff_two_dvd.trans Nat.dvd_iff_mod_eq_zero).symm
  have H := DirectoryGate.branch (k.eq (c 0))
    (.branch (active.comp hs) (.branch even (signedLiteralDirectory weight b)
      (signedLiteralDirectory (-weight) b))
      (DirectoryGate.constant false))
    (.branch (k.eq (c 2)) (.copy b) (DirectoryGate.constant false))
  apply H.equal
  intro x
  by_cases ha : index (shape x) < terms (shape x) <;> by_cases he : Even (index (shape x)) <;>
    simp [machinTermOutputRoute, ha, he]

end RelativizedClasses
