import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.ProductCorrect
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.ModReduction

/-! # Products of addressed dense polynomial records -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

/-- Gaussian numerator coefficients and their single denominator occupy one word record. -/
abbrev scaledPolynomialRecordWidth (q : ℕ) : ℕ := gaussianCoefficientCapacity q + 2 ^ q

/-- Read the modular coefficients and denominator in their standard packed order. -/
noncomputable def scaledPolynomialRecordBits {q : ℕ} (p : GaussianScaledPolynomial) :
    Fin (scaledPolynomialRecordWidth q) → Bool :=
  polynomialWithDenominatorBits (p.numerator.map (gaussianWordReduction q)) p.denominator

/-- Load several readable polynomial records in consecutive fixed-width slots. -/
noncomputable def scaledPolynomialRecordsBits {q count : ℕ} (f : Fin count →
    GaussianScaledPolynomial) :
    Fin (count * scaledPolynomialRecordWidth q) → Bool :=
  (bitSource (scaledPolynomialRecordWidth q)).packBlocks (fun i => scaledPolynomialRecordBits (f i))

/-- Address one bit of a selected polynomial record. -/
theorem scaledPolynomialRecordsBits_at {q count : ℕ} (f : Fin count → GaussianScaledPolynomial)
    (i : Fin count) (k : Fin (scaledPolynomialRecordWidth q)) :
    (bitSource (count * scaledPolynomialRecordWidth q)).contents (scaledPolynomialRecordsBits f) 0
      (i.val * scaledPolynomialRecordWidth q + k.val) = scaledPolynomialRecordBits (f i) k := by
  let w : Fin (count * scaledPolynomialRecordWidth q) :=
    ⟨i.val * scaledPolynomialRecordWidth q + k.val, block_address_lt i k⟩
  rw [show i.val * scaledPolynomialRecordWidth q + k.val = w.val from rfl, bitSource_contents]
  simp only [scaledPolynomialRecordsBits, LayerSchedule.packBlocks, w, block_address_div i k,
    block_address_mod i k, dite_eq_left k.isLt]

/-- Read two addressed source words into the product schedule's two inputs. -/
def scaledPolynomialProductRoute (q left right wire : ℕ) : AddressedGate :=
  let W := scaledPolynomialRecordWidth q
  if wire < W then .copy (left * W + wire) else .copy (right * W + (wire - W))

/-- The product supports any two source slots, including equal slots. -/
abbrev scaledPolynomialProductArm (q count left right : ℕ) : LayerSchedule :=
  (bitSource (count * scaledPolynomialRecordWidth q)).routeInto
    (polynomialWithDenominatorProduct q) (scaledPolynomialProductRoute q left right)

/-- Its elementary multiplication is exact in the common modular representation. -/
theorem scaledPolynomialProductArm_eval {q count : ℕ} (f : Fin count → GaussianScaledPolynomial)
    (left right : Fin count) (i : Fin (scaledPolynomialRecordWidth q)) :
    (scaledPolynomialProductArm q count left.val right.val).circuit.eval
      (scaledPolynomialRecordsBits f) i = scaledPolynomialRecordBits ((f left).mul
        (f right)) i := by
  let W := scaledPolynomialRecordWidth q
  let A := bitSource (count * W)
  let P := polynomialWithDenominatorProduct q
  let x := f left
  let y := f right
  let X := scaledPolynomialRecordBits (q := q) x
  let Y := scaledPolynomialRecordBits (q := q) y
  let source := scaledPolynomialRecordsBits (q := q) f
  have load : (fun j : Fin P.literalCount => (scaledPolynomialProductRoute q left.val right.val
    j.val).eval
      (A.contents source 0)) = carryInputs X Y := by
    funext j
    unfold scaledPolynomialProductRoute carryInputs
    by_cases h : j.val < W
    · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
      exact scaledPolynomialRecordsBits_at f left ⟨j.val, h⟩
    · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
      exact scaledPolynomialRecordsBits_at f right ⟨j.val - W, by
        have hj : j.val < 2 * W := j.isLt; omega⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change P.contents _ P.depth i.val = _
  rw [load, ← P.eval_eq_contents]
  have h := polynomialWithDenominatorProduct_eval (x.numerator.map (gaussianWordReduction q))
    (y.numerator.map (gaussianWordReduction q)) x.denominator y.denominator i
  change P.circuit.eval (carryInputs X Y) i = _ at h
  refine h.trans ?_
  simp only [scaledPolynomialRecordBits, GaussianScaledPolynomial.mul, Nat.cast_mul,
    Polynomial.map_mul]
  rfl

/-- Address selection for the two polynomial words stays in the compact directory. -/
theorem scaledPolynomialProductArmDirectory {q count left right : List Bool → ℕ}
    (hq : UnaryFn q) (hn : DirectoryNat count) (hl : DirectoryNat left) (hr : DirectoryNat right) :
    LayerDirectory (fun x => scaledPolynomialProductArm (q x) (count x) (left x) (right x)) := by
  let N := DirectoryNat.twoPow hq
  let W := ((DirectoryNat.constant 2).mul (N.mul N)).add N
  apply (LayerDirectory.source (hn.mul W)).routeInto (polynomialDenominatorProductDirectory hq)
  intro shape layer wire hs _ hw
  let w := W.comp hs
  exact .branch (hw.lt w) (.copy (((hl.comp hs).mul w).add hw))
    (.copy (((hr.comp hs).mul w).add (hw.sub w)))

end RelativizedClasses