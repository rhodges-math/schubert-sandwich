import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.ExactDivision
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.SquarefreeLayers
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.BitSourcePair

/-! # Recover the integral scale of a squarefree polynomial coefficient -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The first two input words are multiplied, and the third is a signed exact divisor. -/
def integralScaleInputs {q : ℕ} (a b divisor : ℤ) : Fin (2 * 2 ^ q + 2 ^ q) → Bool :=
  (bitSource (2 * 2 ^ q)).carryInputs
    (carryInputs (modularBit (a : Word q)) (modularBit (b : Word q)))
    (modularBit (divisor : Word q))

/-- Retain the divisor beside the product register. -/
abbrev integralScaleProductFrame (q : ℕ) : LayerSchedule :=
  let S := productSchedule q
  let n := 2 ^ q
  (bitSource (2 * n + n)).routeInto (S.carryAlong n)
    (S.carryRoute AddressedGate.copy (fun wire => .copy (2 * n + wire)))

/-- Load the product and the saved divisor into consecutive words. -/
def integralScaleDivisionRoute (q wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  if wire < n then .copy wire else .copy ((productSchedule q).width + (wire - n))

/-- The signed integer result restores the required integral polynomial coefficient. -/
abbrev integralScaleSchedule (q width : ℕ) : LayerSchedule :=
  (integralScaleProductFrame q).routeInto (signedExactDivisionSchedule q width)
    (integralScaleDivisionRoute q)

private theorem integralScaleProductFrame_read {q : ℕ} (a b divisor : ℤ) (bit : Fin (2 ^ q)) :
    let S := productSchedule q
    let P := integralScaleProductFrame q
    let input := integralScaleInputs a b divisor
    (P.contents input P.depth bit.val = modularBit ((a * b : ℤ) : Word q) bit) ∧
      (P.contents input P.depth (S.width + bit.val) = modularBit (divisor : Word q) bit) := by
  intro S P input
  let A := bitSource (2 * 2 ^ q + 2 ^ q)
  let x := carryInputs (modularBit (a : Word q)) (modularBit (b : Word q))
  let y := modularBit (divisor : Word q)
  have hx : (fun i : Fin S.literalCount => (AddressedGate.copy i.val).eval (A.contents
    input 0)) = x :=
    funext (bitSource_append_first x y)
  have hy : (fun i : Fin (2 ^ q) => (AddressedGate.copy (2 * 2 ^ q + i.val)).eval
      (A.contents input 0)) = y := funext (bitSource_append_second x y)
  rw [LayerSchedule.routeCarryAlong_contents, hx, hy]
  constructor
  · rw [S.carryAlong_core _ _ (bit.isLt.trans_le S.resultCount_le), ← S.eval_eq_contents,
    Int.cast_mul]
    exact productSchedule_eval (a : Word q) (b : Word q) bit
  · exact S.carryAlong_retained x y le_rfl bit

/-- The product-division stage gives the exact integer coefficient on all valid input records. -/
theorem integralScaleSchedule_eval {q width : ℕ}
    (hw : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q) (a b divisor value : ℤ)
    (hn : divisor ≠ 0) (hb : divisor.natAbs ≤ 2 ^ width)
    (hf : signedWordFits (2 ^ q) divisor) (hp : |((a * b : ℤ) : ℝ)| ≤ (2 : ℝ) ^ width)
    (he : divisor * value = a * b) (bit : Fin (2 ^ q)) :
    (integralScaleSchedule q width).circuit.eval (integralScaleInputs a b divisor) bit =
      modularBit (value : Word q) bit := by
  let S := signedExactDivisionSchedule q width
  let P := integralScaleProductFrame q
  let input := integralScaleInputs (q := q) a b divisor
  have loaded : (fun j : Fin S.literalCount =>
      (integralScaleDivisionRoute q j.val).eval (P.contents input P.depth)) =
      carryInputs (modularBit ((a * b : ℤ) : Word q)) (modularBit (divisor : Word q)) := by
    funext j
    unfold integralScaleDivisionRoute carryInputs
    by_cases h : j.val < 2 ^ q
    · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
      exact (integralScaleProductFrame_read a b divisor ⟨j.val, h⟩).1
    · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
      let i : Fin (2 ^ q) := ⟨j.val - 2 ^ q, by have hj : j.val < 2 * 2 ^ q := j.isLt; omega⟩
      exact (integralScaleProductFrame_read a b divisor i).2
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change S.contents _ S.depth bit.val = _
  rw [loaded, ← S.eval_eq_contents]
  exact signedExactDivisionSchedule_eval hw (a * b) divisor value hn hb hf hp he bit

/-- Exact division restores the prescribed integer scaling of a coefficient. -/
theorem integralScaleCoefficient_of_reconstruct {q width : ℕ}
    (hw : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    {p N g : ℤ[X]} (hn : N.leadingCoeff ≠ 0)
    (reconstruct : ∀ j, N.leadingCoeff * g.coeff j = p.leadingCoeff * N.coeff j)
    (i : ℕ) (bit : Fin (2 ^ q))
    (hd : N.leadingCoeff.natAbs ≤ 2 ^ width)
    (hf : signedWordFits (2 ^ q) N.leadingCoeff)
    (hprod : |((p.leadingCoeff * N.coeff i : ℤ) : ℝ)| ≤ (2 : ℝ) ^ width) :
    (integralScaleSchedule q width).circuit.eval
        (integralScaleInputs p.leadingCoeff (N.coeff i) N.leadingCoeff) bit =
      modularBit (g.coeff i : Word q) bit :=
  integralScaleSchedule_eval hw _ _ _ _ hn hd hf hprod (reconstruct i) bit

private theorem integralScaleProductFrame_directory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => integralScaleProductFrame (q x)) := by
  let n := DirectoryNat.twoPow hq
  let two := (DirectoryNat.constant 2).mul n
  let S := productDirectory hq
  apply (LayerDirectory.source (two.add n)).routeCarryAlong S n
  · intro shape layer wire _ _ hi
    exact .copy hi
  · intro shape layer wire hs _ hi
    exact .copy ((two.comp hs).add hi)

private theorem integralScaleDivisionRoute_directory {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryRouter (fun x _ wire => integralScaleDivisionRoute (q x) wire) := by
  intro shape layer wire hs _ hi
  let w := DirectoryNat.twoPow (hq.comp hs)
  exact .branch (hi.lt w) (.copy hi) (.copy (((productDirectory hq).width.comp hs).add (hi.sub w)))

/-- The integral restoration uses the multiply and signed division directories. -/
theorem integralScaleDirectory {q width : List Bool → ℕ} (hq : UnaryFn q) (hw : DirectoryNat
    width) :
    LayerDirectory (fun x => integralScaleSchedule (q x) (width x)) :=
  (integralScaleProductFrame_directory hq).routeInto (signedExactDivisionDirectory hq hw)
    (integralScaleDivisionRoute_directory hq)

end RelativizedClasses
