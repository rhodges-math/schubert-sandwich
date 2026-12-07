import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.GeneratedVertex
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Moment.Sides

/-! # Assemble the common polynomial and vertex packet for the contour split -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q
private abbrev P (q : ℕ) := 2 * scaledPolynomialRecordWidth q
private abbrev H (q : ℕ) := P q + 2 * F q

/-- The current node contributes its two polynomials, real center and real slope. -/
noncomputable def splitMomentInputs {q : ℕ} (p r : GaussianScaledPolynomial) (center slope
    : GaussianFraction) :
    Fin (H q) → Bool :=
  (bitSource (P q)).carryInputs (panelPolynomialPair p r)
    (carryInputs (gaussianFractionRecordBits center) (gaussianFractionRecordBits slope))

/-- The center is already present and the other two vertices use the same sampled radius. -/
abbrev splitTriangleVertexBank (q depth denominator precision samples : ℕ) (right : Bool) :
    LayerSchedule :=
  let center := (bitSource (2 * F q)).routeInto (bitSource (F q)) AddressedGate.copy
  center.parallelPair
    ((generatedSplitVertex q depth denominator precision samples right (!right)).parallelPair
      (generatedSplitVertex q depth denominator precision samples right right))

/-- The contour bank's output contains the original two polynomial records and three vertices. -/
abbrev splitMomentVertexFrame (q depth denominator precision samples : ℕ) (right : Bool) :
    LayerSchedule :=
  let A := bitSource (H q)
  ((A.routeInto (bitSource (P q)) AddressedGate.copy)).parallelPair
    (A.routeInto (splitTriangleVertexBank q depth denominator precision samples right)
      (fun i => .copy (P q + i)))

private theorem splitTriangleVertexBank_contents {q depth denominator precision samples : ℕ}
    (hq : 3 ≤ 2 ^ q)
    (hn : samples ≤ 2 ^ depth) (hden : 0 < denominator) (right : Bool) (center slope
      : GaussianFraction)
    (slot : Fin 3) (bit : Fin (F q)) :
    let R := fractionGeometricRadius denominator hden precision samples
    let f := contourPointOperands center (fractionSplitVertex right (!right) center R slope)
      (fractionSplitVertex right right center R slope)
    let A := splitTriangleVertexBank q depth denominator precision samples right
    let input := carryInputs (gaussianFractionRecordBits center) (gaussianFractionRecordBits slope)
    A.contents input A.depth (slot.val * F q + bit.val) = gaussianFractionRecordBits
      (f slot) bit := by
  intro R f A input
  fin_cases slot
  · change A.contents input A.depth (0 * F q + bit.val) = gaussianFractionRecordBits center bit
    have out := LayerSchedule.parallelPair_left
      (a := (bitSource (2 * F q)).routeInto (bitSource (F q)) AddressedGate.copy)
      (b := (generatedSplitVertex q depth denominator precision samples right (!right)).parallelPair
        (generatedSplitVertex q depth denominator precision samples right right)) rfl input bit
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents,
      LayerSchedule.routeInto_contents (bitSource (2 * F q)) (bitSource (F q)) AddressedGate.copy,
      bitSource_contents] at out
    rw [zero_mul, zero_add]
    exact out.trans
      (bitSource_carryInputs_first (gaussianFractionRecordBits center) (gaussianFractionRecordBits
        slope) bit)
  · change A.contents input A.depth (1 * F q + bit.val) =
      gaussianFractionRecordBits (fractionSplitVertex right (!right) center R slope) bit
    have out := LayerSchedule.parallelPair_right
      (a := (bitSource (2 * F q)).routeInto (bitSource (F q)) AddressedGate.copy)
      (b := (generatedSplitVertex q depth denominator precision samples right (!right)).parallelPair
        (generatedSplitVertex q depth denominator precision samples right right)) rfl input
      (bit.castLE (Nat.le_add_right _ _))
    have second := LayerSchedule.parallelPair_left
      (a := generatedSplitVertex q depth denominator precision samples right (!right))
      (b := generatedSplitVertex q depth denominator precision samples right right) rfl input bit
    have third := generatedSplitVertex_eval (depth := depth) (precision := precision) hq hn
      hden right (!right)
      center slope bit
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at out second
    rw [LayerSchedule.eval_eq_contents] at third
    rw [one_mul]
    exact out.trans (second.trans third)
  · change A.contents input A.depth (2 * F q + bit.val) =
      gaussianFractionRecordBits (fractionSplitVertex right right center R slope) bit
    have out := LayerSchedule.parallelPair_right
      (a := (bitSource (2 * F q)).routeInto (bitSource (F q)) AddressedGate.copy)
      (b := (generatedSplitVertex q depth denominator precision samples right (!right)).parallelPair
        (generatedSplitVertex q depth denominator precision samples right right)) rfl input
      ⟨F q + bit.val, Nat.add_lt_add_left bit.isLt _⟩
    have second := LayerSchedule.parallelPair_right
      (a := generatedSplitVertex q depth denominator precision samples right (!right))
      (b := generatedSplitVertex q depth denominator precision samples right right) rfl input bit
    have third := generatedSplitVertex_eval (depth := depth) (precision := precision) hq hn
      hden right right
      center slope bit
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at out second
    rw [LayerSchedule.eval_eq_contents] at third
    rw [show 2 * F q + bit.val = F q + (F q + bit.val) by omega]
    exact out.trans (second.trans third)

/-- Once the vertices are evaluated, the side schedules receive the exact packed packet. -/
theorem splitMomentVertexFrame_load {q depth denominator precision samples : ℕ} (hq : 3 ≤ 2 ^ q)
    (hn : samples ≤ 2 ^ depth) (hden : 0 < denominator) (right : Bool) (p r
      : GaussianScaledPolynomial)
    (center slope : GaussianFraction) (i : Fin (P q + 3 * F q)) :
    let radius := fractionGeometricRadius denominator hden precision samples
    let vertices := contourPointOperands center (fractionSplitVertex right (!right) center
      radius slope)
      (fractionSplitVertex right right center radius slope)
    let S := splitMomentVertexFrame q depth denominator precision samples right
    S.contents (splitMomentInputs p r center slope) S.depth i.val = contourVertexInputs p r
      vertices i := by
  intro radius vertices S
  let input := splitMomentInputs (q := q) p r center slope
  let pol := panelPolynomialPair (q := q) p r
  let side := carryInputs (gaussianFractionRecordBits (q := q) center) (gaussianFractionRecordBits
    slope)
  let enc := gaussianFractionRecordsBits (q := q) vertices
  change S.contents input S.depth i.val = (bitSource (P q)).carryInputs pol enc i
  unfold LayerSchedule.carryInputs
  by_cases hi : i.val < P q
  · rw [dite_eq_left hi, bitSource_read pol i.val hi]
    have out := LayerSchedule.parallelPair_left
      (a := (bitSource (H q)).routeInto (bitSource (P q)) AddressedGate.copy)
      (b := (bitSource (H q)).routeInto (splitTriangleVertexBank q depth denominator precision
        samples right)
        (fun j => .copy (P q + j))) rfl input ⟨i.val, hi⟩
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents,
      LayerSchedule.routeInto_contents (bitSource (H q)) (bitSource (P q)) AddressedGate.copy,
      bitSource_contents] at out
    exact out.trans (bitSource_append_first pol side ⟨i.val, hi⟩)
  · rw [dite_eq_right hi]
    let j : Fin (3 * F q) := ⟨i.val - P q, by have h := i.isLt; omega⟩
    obtain ⟨slot, bit, e⟩ := exists_block_address j
    let b : Fin ((bitSource (H q)).routeInto (splitTriangleVertexBank q depth denominator precision
      samples right)
        (fun j => .copy (P q + j))).resultCount :=
      ⟨j.val, by have h := j.isLt; change j.val < F q + (F q + F q); omega⟩
    have out := LayerSchedule.parallelPair_right
      (a := (bitSource (H q)).routeInto (bitSource (P q)) AddressedGate.copy)
      (b := (bitSource (H q)).routeInto (splitTriangleVertexBank q depth denominator precision
        samples right)
        (fun j => .copy (P q + j))) rfl input b
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents,
      LayerSchedule.routeInto_contents (bitSource (H q))
        (splitTriangleVertexBank q depth denominator precision samples right) (fun j => .copy
          (P q + j))] at out
    have E : i.val = P q + b.val := by change i.val = P q + (i.val - P q); omega
    have read := splitTriangleVertexBank_contents (depth := depth) (precision := precision)
      hq hn hden right
      center slope slot bit
    have packet := gaussianFractionRecordsBits_block_read vertices slot bit
    rw [← e] at packet read
    refine (congrArg (S.contents input S.depth) E).trans (out.trans ?_)
    refine (congrArg (fun f => (splitTriangleVertexBank q depth denominator precision samples
      right).contents f
      (splitTriangleVertexBank q depth denominator precision samples right).depth b.val)
      (funext (bitSource_append_second pol side))).trans ?_
    exact read.trans ((bitSource_read enc j.val j.isLt).symm.trans packet).symm

/-- The pair of vertex generators shares the same compact geometric data. -/
theorem splitMomentVertexFrameDirectory {q depth denominator precision samples : List Bool → ℕ}
    (hq : UnaryFn q) (hd : UnaryFn depth) (hdn : DirectoryNat denominator) (hp : DirectoryNat
      precision)
    (hn : DirectoryNat samples) (right : Bool) :
    LayerDirectory (fun x => splitMomentVertexFrame (q x) (depth x) (denominator x) (precision x)
      (samples x) right) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let f := (c 3).mul n
  let w := (c 2).mul (((c 2).mul (n.mul n)).add n)
  let A := LayerDirectory.source (w.add ((c 2).mul f))
  let poly := A.routeInto (LayerDirectory.source w) (route := fun _ => AddressedGate.copy)
    (fun {_shape _layer _wire} _ _ i => .copy i)
  let center := (LayerDirectory.source ((c 2).mul f)).routeInto (LayerDirectory.source f)
    (route := fun _ => AddressedGate.copy) (fun {_shape _layer _wire} _ _ i => .copy i)
  let left := generatedSplitVertexDirectory hq hd hdn hp hn right (!right)
  let last := generatedSplitVertexDirectory hq hd hdn hp hn right right
  let vertex := center.parallelPair (left.parallelPair last)
  exact poly.parallelPair (A.routeInto vertex (route := fun x j => .copy (P (q x) + j))
    (fun {_shape _layer _wire} hs _ j => .copy ((w.comp hs).add j)))

end RelativizedClasses
