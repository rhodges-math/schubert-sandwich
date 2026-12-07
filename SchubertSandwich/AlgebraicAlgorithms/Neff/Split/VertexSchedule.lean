import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionSlots
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourDisplacementSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.ImaginaryUnitSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.FractionContour

/-! # Oriented contour vertices from their three rational records -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- The three consecutive records hold the center, radius and slope. -/
def splitVertexOperands (center radius slope : GaussianFraction) (i : Fin 3) : GaussianFraction :=
  if i.val = 0 then center else if i.val = 1 then radius else slope

/-- The left side negates the radius after selecting its source slot. -/
abbrev splitVertexSignedRadius (q : ℕ) (right : Bool) : LayerSchedule :=
  (fractionSlotSchedule q 3 1).routeInto
    (if right then bitSource (F q) else gaussianFractionNegationSchedule q) AddressedGate.copy

/-- Compute the real displacement contribution and add the center. -/
abbrev splitVertexRealArm (q : ℕ) (right : Bool) : LayerSchedule :=
  ((fractionSlotSchedule q 3 0).parallelPair (splitVertexSignedRadius q right)).routeInto
    (gaussianFractionSchedule q .add) AddressedGate.copy

/-- Multiply the radius by the slope and then by the chosen imaginary unit. -/
abbrev splitVertexImagArm (q : ℕ) (upper : Bool) : LayerSchedule :=
  (fractionBinarySchedule q 3 1 2 .mul).routeInto (imaginaryUnitFractionSchedule q upper)
    AddressedGate.copy

/-- The two displacement terms run together and produce one exact Gaussian vertex. -/
abbrev fractionSplitVertexSchedule (q : ℕ) (right upper : Bool) : LayerSchedule :=
  ((splitVertexRealArm q right).parallelPair (splitVertexImagArm q upper)).routeInto
    (gaussianFractionSchedule q .add) AddressedGate.copy

private theorem splitVertexRadius_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) (right : Bool)
    (center radius slope : GaussianFraction) (i : Fin (splitVertexSignedRadius q
      right).resultCount) :
    (splitVertexSignedRadius q right).circuit.eval
      (gaussianFractionRecordsBits (splitVertexOperands center radius slope)) i =
      gaussianFractionRecordBits (if right then radius else radius.neg)
        (i.cast (by cases right <;> rfl)) := by
  let f := splitVertexOperands center radius slope
  let A := fractionSlotSchedule q 3 1
  let input := gaussianFractionRecordsBits (q := q) f
  have eq : (fun j : Fin (F q) => (AddressedGate.copy j.val).eval (A.contents input A.depth)) =
      gaussianFractionRecordBits radius := by
    funext j
    rw [AddressedGate.eval, ← A.eval_eq_contents input (show Fin A.resultCount from j)]
    exact fractionSlotSchedule_eval f 1 j
  cases right
  · change (A.routeInto (gaussianFractionNegationSchedule q) AddressedGate.copy).circuit.eval
      input i = _
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, eq,
      ← LayerSchedule.eval_eq_contents]
    exact gaussianFractionNegationSchedule_eval hq radius _
  · change (A.routeInto (bitSource (F q)) AddressedGate.copy).circuit.eval input i = _
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, eq]
    exact bitSource_contents (gaussianFractionRecordBits (q := q) radius) ⟨i.val, i.isLt⟩

private theorem splitVertexRealArm_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) (right : Bool)
    (center radius slope : GaussianFraction) (i : Fin (F q)) :
    (splitVertexRealArm q right).circuit.eval
      (gaussianFractionRecordsBits (splitVertexOperands center radius slope)) i =
      gaussianFractionRecordBits (center.add (if right then radius else radius.neg)) i := by
  let A := fractionSlotSchedule q 3 0
  let B := splitVertexSignedRadius q right
  let G := gaussianFractionSchedule q .add
  let f := splitVertexOperands center radius slope
  let input := gaussianFractionRecordsBits (q := q) f
  let r := if right then radius else radius.neg
  have load : (fun j : Fin G.literalCount => (AddressedGate.copy j.val).eval
      ((A.parallelPair B).contents input (A.parallelPair B).depth)) =
      binaryBitInputs (gaussianFractionLiteralCount q .add) (gaussianFractionRecordBits center)
        (gaussianFractionRecordBits r) := by
    have hBA : B.resultCount = A.resultCount := by cases right <;> rfl
    have h := LayerSchedule.parallelPair_load (A := A) (B := B) rfl hBA input
      (gaussianFractionRecordBits (q := q) center) (gaussianFractionRecordBits (q := q) r)
      (fractionSlotSchedule_eval f 0)
      (fun j => splitVertexRadius_eval hq right center radius slope j)
    funext j
    have hj : j.val < 2 * A.resultCount := (Fin.cast (gaussianFractionLiteralCount q .add) j).isLt
    exact congrFun h ⟨j.val, hj⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change G.contents _ G.depth i.val = _
  rw [load, ← G.eval_eq_contents]
  exact gaussianFractionRecord_eval hq .add center r (fun h => by cases h) i

private theorem splitVertexImagArm_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) (upper : Bool)
    (center radius slope : GaussianFraction) (i : Fin (F q)) :
    (splitVertexImagArm q upper).circuit.eval
      (gaussianFractionRecordsBits (splitVertexOperands center radius slope)) i =
      gaussianFractionRecordBits ((GaussianFraction.ofInt 0 (if upper then 1 else -1)).mul
        (radius.mul slope)) i := by
  let S := fractionBinarySchedule q 3 1 2 .mul
  let M := imaginaryUnitFractionSchedule q upper
  let f := splitVertexOperands center radius slope
  let input := gaussianFractionRecordsBits (q := q) f
  have load : (fun j : Fin M.literalCount => (AddressedGate.copy j.val).eval
      (S.contents input S.depth)) = gaussianFractionRecordBits (radius.mul slope) := by
    funext j
    rw [AddressedGate.eval, ← S.eval_eq_contents input (show Fin S.resultCount from j)]
    exact fractionBinarySchedule_eval hq f 1 2 .mul (fun h => by cases h) j
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change M.contents _ M.depth i.val = _
  rw [load, ← M.eval_eq_contents]
  exact imaginaryUnitFractionSchedule_eval hq upper (radius.mul slope) i

/-- Each oriented vertex agrees with Neff's exact directed-side formula. -/
theorem fractionSplitVertexSchedule_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) (right upper : Bool)
    (center radius slope : GaussianFraction) (i : Fin (F q)) :
    (fractionSplitVertexSchedule q right upper).circuit.eval
      (gaussianFractionRecordsBits (splitVertexOperands center radius slope)) i =
      gaussianFractionRecordBits (fractionSplitVertex right upper center radius slope) i := by
  let A := splitVertexRealArm q right
  let B := splitVertexImagArm q upper
  let G := gaussianFractionSchedule q .add
  let input := gaussianFractionRecordsBits (q := q) (splitVertexOperands center radius slope)
  let a := center.add (if right then radius else radius.neg)
  let b := (GaussianFraction.ofInt 0 (if upper then 1 else -1)).mul (radius.mul slope)
  have load : (fun j : Fin G.literalCount => (AddressedGate.copy j.val).eval
      ((A.parallelPair B).contents input (A.parallelPair B).depth)) =
      binaryBitInputs (gaussianFractionLiteralCount q .add) (gaussianFractionRecordBits a)
        (gaussianFractionRecordBits b) := by
    have h := LayerSchedule.parallelPair_load (A := A) (B := B) rfl rfl input _ _
      (splitVertexRealArm_eval hq right center radius slope) (splitVertexImagArm_eval hq upper
        center radius slope)
    funext j
    have hj : j.val < 2 * A.resultCount := (Fin.cast (gaussianFractionLiteralCount q .add) j).isLt
    exact congrFun h ⟨j.val, hj⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change G.contents _ G.depth i.val = _
  rw [load, ← G.eval_eq_contents]
  exact gaussianFractionRecord_eval hq .add a b (fun h => by cases h) i

/-- All inputs and both orientations have compact layer descriptors. -/
theorem fractionSplitVertexDirectory {q : List Bool → ℕ} (hq : UnaryFn q) (right upper : Bool) :
    LayerDirectory (fun x => fractionSplitVertexSchedule (q x) right upper) := by
  let c := DirectoryNat.constant
  let f := (c 3).mul (DirectoryNat.twoPow hq)
  let a := fractionSlotDirectory hq (c 3) (c 0)
  let z := fractionSlotDirectory hq (c 3) (c 1)
  have R : LayerDirectory (fun x => splitVertexSignedRadius (q x) right) := by
    cases right
    · exact z.routeInto (gaussianFractionNegationDirectory hq) (fun {_shape _layer _wire} _
        _ h => .copy h)
    · exact z.routeInto (LayerDirectory.source f) (fun {_shape _layer _wire} _ _ h => .copy h)
  let add := gaussianFractionDirectory hq .add
  let L := (a.parallelPair R).routeInto add (route := fun _ => AddressedGate.copy) (fun {_shape
    _layer _wire} _ _ h => DirectoryGate.copy h)
  let I := (fractionBinaryDirectory hq (c 3) (c 1) (c 2) .mul).routeInto
    (imaginaryUnitFractionDirectory hq upper) (route := fun _ => AddressedGate.copy) (fun {_shape
      _layer _wire} _ _ h => DirectoryGate.copy h)
  exact (L.parallelPair I).routeInto add (fun {_shape _layer _wire} _ _ h => .copy h)

end RelativizedClasses