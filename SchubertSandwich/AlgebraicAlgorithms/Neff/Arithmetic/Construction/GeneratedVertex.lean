import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.VertexSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourPanelEndpoints
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.GeometricRadiusSchedule

/-! # Read both generated triangle vertices from the center and slope -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- In the common-input pair, the source contributes the center and slope, and the generator
contributes the radius. -/
abbrev generatedRadiusFrame (q depth denominator precision samples : ℕ) : LayerSchedule :=
  (bitSource (2 * F q)).parallelPair
    ((fractionGeometricRadiusSchedule q depth denominator precision samples).ignoreLiterals
      (2 * F q))

/-- Exchange the order of the last two records for the exact vertex computation. -/
def generatedVertexRoute (q wire : ℕ) : AddressedGate :=
  if wire < F q then .copy wire
  else if wire < 2 * F q then .copy (F q + wire)
  else .copy (wire - F q)

/-- A fixed orientation uses the same generated radius and the two given input fractions. -/
abbrev generatedSplitVertex (q depth denominator precision samples : ℕ) (right upper : Bool)
    : LayerSchedule :=
  (generatedRadiusFrame q depth denominator precision samples).routeInto
    (fractionSplitVertexSchedule q right upper) (generatedVertexRoute q)

private theorem generatedRadiusFrame_load {q depth denominator precision samples : ℕ}
    (hq : 3 ≤ 2 ^ q)
    (hs : samples ≤ 2 ^ depth) (hd : 0 < denominator) (center slope : GaussianFraction) :
    let S := generatedRadiusFrame q depth denominator precision samples
    let input := carryInputs (gaussianFractionRecordBits center) (gaussianFractionRecordBits slope)
    let R := fractionGeometricRadius denominator hd precision samples
    (fun i : Fin (2 * F q + F q) => S.contents input S.depth i.val) =
      (bitSource (2 * F q)).carryInputs input (gaussianFractionRecordBits R) := by
  intro S input R
  let P := fractionGeometricRadiusSchedule q depth denominator precision samples
  let A := bitSource (2 * F q)
  let B := P.ignoreLiterals (2 * F q)
  apply LayerSchedule.parallelPair_append (A := A) (B := B) rfl input
  · intro i
    rw [A.eval_eq_contents, bitSource_contents]
  · intro i
    rw [P.ignoreLiterals_eval rfl]
    exact fractionGeometricRadiusSchedule_eval hq hs hd _ i

private theorem generatedVertexInput_load {q depth denominator precision samples : ℕ}
    (hq : 3 ≤ 2 ^ q)
    (hs : samples ≤ 2 ^ depth) (hd : 0 < denominator) (center slope : GaussianFraction) :
    let S := generatedRadiusFrame q depth denominator precision samples
    let input := carryInputs (gaussianFractionRecordBits center) (gaussianFractionRecordBits slope)
    let R := fractionGeometricRadius denominator hd precision samples
    (fun i : Fin (3 * F q) => (generatedVertexRoute q i.val).eval (S.contents input S.depth)) =
      gaussianFractionRecordsBits (splitVertexOperands center R slope) := by
  intro S input R
  let centerBits := gaussianFractionRecordBits (q := q) center
  let slopeBits := gaussianFractionRecordBits (q := q) slope
  let radiusBits := gaussianFractionRecordBits (q := q) R
  have frame := generatedRadiusFrame_load (precision := precision) hq hs hd center slope
  have C (i : Fin (F q)) : S.contents input S.depth i.val = centerBits i := by
    have e := congrFun frame (show Fin (2 * F q + F q) from ⟨i.val, by have h := i.isLt; omega⟩)
    exact e.trans <| (dite_eq_left (by have h := i.isLt; omega : i.val < 2 * F q)).trans
      (bitSource_carryInputs_first centerBits slopeBits i)
  have L (i : Fin (F q)) : S.contents input S.depth (F q + i.val) = slopeBits i := by
    have e := congrFun frame (show Fin (2 * F q + F q) from ⟨F q + i.val, by
      have h := i.isLt; omega⟩)
    exact e.trans <| (dite_eq_left (by have h := i.isLt; omega : F q + i.val < 2 * F q)).trans
      (bitSource_carryInputs_second centerBits slopeBits i)
  have G (i : Fin (F q)) : S.contents input S.depth (2 * F q + i.val) = radiusBits i := by
    have e := congrFun frame (show Fin (2 * F q + F q) from ⟨2 * F q + i.val, by
      have h := i.isLt; omega⟩)
    refine e.trans ((dite_eq_right (by omega : ¬2 * F q + i.val < 2 * F q)).trans ?_)
    exact congrArg radiusBits (Fin.ext (Nat.add_sub_cancel_left _ _))
  funext i
  obtain ⟨slot, j, e⟩ := exists_block_address i
  have out := (bitSource_contents (gaussianFractionRecordsBits (q := q) (splitVertexOperands
    center R slope))
    ⟨slot.val * F q + j.val, block_address_lt slot j⟩).symm.trans
    (gaussianFractionRecordsBits_block_read (q := q) (splitVertexOperands center R slope) slot j)
  rw [show i = ⟨slot.val * F q + j.val, block_address_lt slot j⟩ from Fin.ext e, out]
  unfold splitVertexOperands
  fin_cases slot
  · change (generatedVertexRoute q (0 * F q + j.val)).eval _ = centerBits j
    rw [zero_mul, zero_add, generatedVertexRoute, ite_eq_left j.isLt, AddressedGate.eval]
    exact C j
  · change (generatedVertexRoute q (1 * F q + j.val)).eval _ = radiusBits j
    rw [one_mul, generatedVertexRoute, ite_eq_right (by omega : ¬F q + j.val < F q),
      ite_eq_left (by have h := j.isLt; omega : F q + j.val < 2 * F q), AddressedGate.eval]
    exact (congrArg (S.contents input S.depth)
      (by omega : F q + (F q + j.val) = 2 * F q + j.val)).trans (G j)
  · change (generatedVertexRoute q (2 * F q + j.val)).eval _ = slopeBits j
    rw [generatedVertexRoute, ite_eq_right (by omega : ¬2 * F q + j.val < F q),
      ite_eq_right (by omega : ¬2 * F q + j.val < 2 * F q), AddressedGate.eval]
    exact (congrArg (S.contents input S.depth)
      (by omega : 2 * F q + j.val - F q = F q + j.val)).trans (L j)

/-- The generated slot is the exact Gaussian fraction for the selected vertex. -/
theorem generatedSplitVertex_eval {q depth denominator precision samples : ℕ} (hq : 3 ≤ 2 ^ q)
    (hs : samples ≤ 2 ^ depth) (hd : 0 < denominator) (right upper : Bool)
    (center slope : GaussianFraction) (i : Fin (F q)) :
    (generatedSplitVertex q depth denominator precision samples right upper).circuit.eval
      (carryInputs (gaussianFractionRecordBits center) (gaussianFractionRecordBits slope)) i =
        gaussianFractionRecordBits
          (fractionSplitVertex right upper center (fractionGeometricRadius denominator hd precision
            samples) slope) i := by
  let G := fractionSplitVertexSchedule q right upper
  have load : (fun i : Fin G.literalCount => (generatedVertexRoute q i.val).eval
      ((generatedRadiusFrame q depth denominator precision samples).contents
        (carryInputs (gaussianFractionRecordBits center) (gaussianFractionRecordBits slope))
        (generatedRadiusFrame q depth denominator precision samples).depth)) =
      gaussianFractionRecordsBits
        (splitVertexOperands center (fractionGeometricRadius denominator hd precision
          samples) slope) :=
    generatedVertexInput_load (q := q) (depth := depth) (precision := precision) hq hs hd
      center slope
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change G.contents _ G.depth i.val = _
  rw [load, ← G.eval_eq_contents]
  exact fractionSplitVertexSchedule_eval hq right upper center _ slope i

/-- The compact descriptor exchanges record positions without unfolding the geometric series. -/
theorem generatedSplitVertexDirectory {q depth denominator precision samples : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn depth) (hd : DirectoryNat denominator)
    (hp : DirectoryNat precision) (hs : DirectoryNat samples) (right upper : Bool) :
    LayerDirectory (fun x => generatedSplitVertex (q x) (depth x) (denominator x) (precision x)
      (samples x) right upper) := by
  let c := DirectoryNat.constant
  let f := (c 3).mul (DirectoryNat.twoPow hq)
  let H := (c 2).mul f
  let source := LayerDirectory.source H
  let radius := (fractionGeometricRadiusDirectory hq ht hd hp hs).ignoreLiterals H
  apply (source.parallelPair radius).routeInto (fractionSplitVertexDirectory hq right upper)
  intro shape layer wire hx _ hw
  let W := f.comp hx
  exact .branch (hw.lt W) (.copy hw)
    (.branch (hw.lt ((c 2).mul W)) (.copy (W.add hw)) (.copy (hw.sub W)))

end RelativizedClasses
