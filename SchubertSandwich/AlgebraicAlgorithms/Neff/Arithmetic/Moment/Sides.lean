import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourSideParameters
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Moment.Normalization
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.ContourGuard

/-! # The two slanted sides and the vertical side of a single oriented triangle -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q
private abbrev P (q : ℕ) := 2 * scaledPolynomialRecordWidth q
private abbrev H (q : ℕ) := P q + 3 * F q

/-- After the two polynomial records, the vertices are stored in boundary order. -/
noncomputable def contourVertexInputs {q : ℕ} (p r : GaussianScaledPolynomial)
    (vertices : Fin 3 → GaussianFraction) : Fin (H q) → Bool :=
  (bitSource (P q)).carryInputs (panelPolynomialPair p r) (gaussianFractionRecordsBits vertices)

/-- Retain the polynomial prefix, then choose the two side vertices by index. -/
def contourVertexRoute (q first last wire : ℕ) : AddressedGate :=
  if wire < P q then .copy wire
  else if wire - P q < F q then .copy (P q + (first * F q + (wire - P q)))
  else .copy (P q + (last * F q + (wire - P q - F q)))

/-- Load any one side from the three-vertex frame. -/
abbrev contourSideArm (q first last : ℕ) (side : LayerSchedule) : LayerSchedule :=
  (bitSource (H q)).routeInto side (contourVertexRoute q first last)

/-- Every specified side is read in its directed endpoint order. -/
theorem contourSideArm_eval {q : ℕ} (p r : GaussianScaledPolynomial) (vertices : Fin 3 →
    GaussianFraction)
    (first last : Fin 3) (side : LayerSchedule) (hliteral : side.literalCount = P q + 2 * F q)
    (i : Fin side.resultCount) :
    (contourSideArm q first.val last.val side).circuit.eval (contourVertexInputs p r vertices) i =
      side.circuit.eval (fun j => contourSideInputs p r (vertices first) (vertices last)
        (j.cast hliteral)) i := by
  let A := bitSource (H q)
  let pol := panelPolynomialPair (q := q) p r
  let encoded := gaussianFractionRecordsBits (q := q) vertices
  let inp := contourVertexInputs (q := q) p r vertices
  let left := gaussianFractionRecordBits (q := q) (vertices first)
  let right := gaussianFractionRecordBits (q := q) (vertices last)
  have load : (fun j : Fin side.literalCount => (contourVertexRoute q first.val last.val j.val).eval
      (A.contents inp 0)) = fun j => contourSideInputs p r (vertices first) (vertices last)
        (j.cast hliteral) := by
    funext j
    let i := j.cast hliteral
    change (contourVertexRoute q first.val last.val i.val).eval (A.contents inp 0) =
      (bitSource (P q)).carryInputs pol (carryInputs left right) i
    simp only [contourVertexRoute, LayerSchedule.carryInputs]
    by_cases hp : i.val < P q
    · rw [ite_eq_left hp, dite_eq_left hp, AddressedGate.eval]
      exact (bitSource_append_first pol encoded ⟨i.val, hp⟩).trans (bitSource_read pol
        i.val hp).symm
    · rw [ite_eq_right hp, dite_eq_right hp]
      have hb := i.isLt
      by_cases h : i.val - P q < F q
      · rw [ite_eq_left h, AddressedGate.eval]
        let b : Fin (F q) := ⟨i.val - P q, h⟩
        let k : Fin (3 * F q) := ⟨first.val * F q + b.val, block_address_lt first b⟩
        refine (bitSource_append_second pol encoded k).trans ?_
        have out := gaussianFractionRecordsBits_block_read vertices first b
        refine (bitSource_read encoded k.val k.isLt).symm.trans (out.trans ?_)
        rw [carryInputs, dite_eq_left h]
      · rw [ite_eq_right h, AddressedGate.eval]
        let b : Fin (F q) := ⟨i.val - P q - F q, by omega⟩
        let k : Fin (3 * F q) := ⟨last.val * F q + b.val, block_address_lt last b⟩
        refine (bitSource_append_second pol encoded k).trans ?_
        have out := gaussianFractionRecordsBits_block_read vertices last b
        refine (bitSource_read encoded k.val k.isLt).symm.trans (out.trans ?_)
        rw [carryInputs, dite_eq_right h]
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change side.contents _ side.depth i.val = _
  rw [load, ← side.eval_eq_contents]

/-- The side routing is an affine address selection and preserves the side descriptor. -/
theorem contourSideArmDirectory {q first last : List Bool → ℕ}
    (hq : UnaryFn q) (hf : DirectoryNat first) (hl : DirectoryNat last)
    {side : List Bool → LayerSchedule} (hside : LayerDirectory side) :
    LayerDirectory (fun x => contourSideArm (q x) (first x) (last x) (side x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let f := (c 3).mul n
  let w := (c 2).mul (((c 2).mul (n.mul n)).add n)
  apply (LayerDirectory.source (w.add ((c 3).mul f))).routeInto hside
  intro shape layer wire hs _ hw
  let b := f.comp hs
  let pre := w.comp hs
  let k := hw.sub pre
  exact .branch (hw.lt pre) (.copy hw)
    (.branch (k.lt b) (.copy (pre.add (((hf.comp hs).mul b).add k)))
      (.copy (pre.add (((hl.comp hs).mul b).add (k.sub b)))))

/-- Orient the sum along center-to-left, left-to-last, and last-to-center. -/
abbrev contourOrientedSum (q : ℕ) (first vertical last : LayerSchedule) : LayerSchedule :=
  let A := contourSideArm q 0 1 first
  let B := contourSideArm q 1 2 vertical
  let C := (contourSideArm q 0 2 last).routeInto (gaussianFractionNegationSchedule q)
    AddressedGate.copy
  combineGaussianFractions q .add (combineGaussianFractions q .add A B) C

/-- The two increasing-parameter rays enter with opposite steering signs. -/
theorem contourOrientedSum_eval {q : ℕ} (hq : 3 ≤ 2 ^ q)
    (p r : GaussianScaledPolynomial) (vertices : Fin 3 → GaussianFraction) (a b c
      : GaussianFraction)
    {L V R : LayerSchedule} (hL : L.literalCount = P q + 2 * F q) (hV : V.literalCount
      = P q + 2 * F q)
    (hR : R.literalCount = P q + 2 * F q)
    (rL : L.resultCount = F q) (rV : V.resultCount = F q) (rR : R.resultCount = F q)
    (runL : ∀ i : Fin (F q), L.circuit.eval (fun j => contourSideInputs p r (vertices 0)
      (vertices 1) (j.cast hL))
      (i.cast rL.symm) = gaussianFractionRecordBits a i)
    (runV : ∀ i : Fin (F q), V.circuit.eval (fun j => contourSideInputs p r (vertices 1)
      (vertices 2) (j.cast hV))
      (i.cast rV.symm) = gaussianFractionRecordBits b i)
    (runR : ∀ i : Fin (F q), R.circuit.eval (fun j => contourSideInputs p r (vertices 0)
      (vertices 2) (j.cast hR))
      (i.cast rR.symm) = gaussianFractionRecordBits c i)
    (i : Fin (F q)) :
    (contourOrientedSum q L V R).circuit.eval (contourVertexInputs p r vertices) i =
      gaussianFractionRecordBits ((a.add b).add c.neg) i := by
  let A := contourSideArm q 0 1 L
  let B := contourSideArm q 1 2 V
  let E := contourSideArm q 0 2 R
  let N := gaussianFractionNegationSchedule q
  let C := E.routeInto N AddressedGate.copy
  let D := combineGaussianFractions q .add A B
  let inp := contourVertexInputs (q := q) p r vertices
  have ab (k : Fin (F q)) : D.circuit.eval inp k = gaussianFractionRecordBits (a.add b) k := by
    refine combineGaussianFractions_eval (A := A) (B := B) hq rfl rL rV inp a b .add ?_ ?_ ?_ k
    · intro j
      exact (contourSideArm_eval p r vertices 0 1 L hL (j.cast rL.symm)).trans (runL j)
    · intro j
      exact (contourSideArm_eval p r vertices 1 2 V hV (j.cast rV.symm)).trans (runV j)
    · intro h
      cases h
  have cc (k : Fin (F q)) : C.circuit.eval inp k = gaussianFractionRecordBits c.neg k := by
    have load : (fun j : Fin N.literalCount => (AddressedGate.copy j.val).eval (E.contents
      inp E.depth)) =
        gaussianFractionRecordBits c := by
      funext j
      have out := contourSideArm_eval p r vertices 0 2 R hR (j.cast rR.symm)
      exact (E.eval_eq_contents inp (j.cast rR.symm)).symm.trans (out.trans (runR j))
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
    change N.contents _ N.depth k.val = _
    rw [load, ← N.eval_eq_contents]
    exact gaussianFractionNegationSchedule_eval hq c k
  have main := combineGaussianFractions_eval (A := D) (B := C) hq rfl rfl rfl inp (a.add b)
    c.neg .add ab cc
    (fun h => by cases h) i
  rw [LayerSchedule.eval_eq_contents] at main ⊢
  exact main

/-- Only the two vertex indices and the orientation of the final ray are fixed by this stage. -/
theorem contourOrientedSumDirectory {q : List Bool → ℕ} (hq : UnaryFn q)
    {L V R : List Bool → LayerSchedule} (hL : LayerDirectory L) (hV : LayerDirectory V)
      (hR : LayerDirectory R) :
    LayerDirectory (fun x => contourOrientedSum (q x) (L x) (V x) (R x)) := by
  let c := DirectoryNat.constant
  let A := contourSideArmDirectory hq (c 0) (c 1) hL
  let B := contourSideArmDirectory hq (c 1) (c 2) hV
  let C := (contourSideArmDirectory hq (c 0) (c 2) hR).routeInto (gaussianFractionNegationDirectory
    hq) (route := fun _ => AddressedGate.copy)
    (fun {_shape _layer _wire} _ _ i => DirectoryGate.copy i)
  exact combineGaussianFractionsDirectory hq .add (combineGaussianFractionsDirectory hq .add A B) C

end RelativizedClasses
