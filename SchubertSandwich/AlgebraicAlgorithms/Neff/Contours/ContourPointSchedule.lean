import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourDisplacementSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionSlots
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.FractionContour

/-! # Exact affine interpolation of a contour point -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- The point calculation takes the starting vertex, the ending vertex and the parameter. -/
def contourPointOperands (a b t : GaussianFraction) (i : Fin 3) : GaussianFraction :=
  if i.val = 0 then a else if i.val = 1 then b else t

/-- Preserve the starting vertex and the parameter while computing the displacement. -/
def contourPointKeep (q i : ℕ) : AddressedGate :=
  if i < F q then .copy i else .copy (F q + i)

/-- The schedule that forms the contour-point displacements used by the Taylor panel. -/
abbrev contourPointDisplacementFrame (q : ℕ) : LayerSchedule :=
  let S := contourDisplacementSchedule q
  (bitSource (3 * F q)).routeInto (S.carryAlong (2 * F q))
    (S.carryRoute AddressedGate.copy (contourPointKeep q))

/-- Present the starting vertex, the parameter, and the displacement in that order. -/
def contourPointProductRoute (q i : ℕ) : AddressedGate :=
  if i < 2 * F q then .copy ((contourDisplacementSchedule q).width + i)
  else .copy (i - 2 * F q)

/-- Multiply by the parameter and retain the starting vertex for the final sum. -/
abbrev contourPointProductFrame (q : ℕ) : LayerSchedule :=
  let S := fractionBinarySchedule q 3 1 2 .mul
  (contourPointDisplacementFrame q).routeInto (S.carryAlong (F q))
    (S.carryRoute (contourPointProductRoute q) (fun i => .copy ((contourDisplacementSchedule
      q).width + i)))

/-- The two words are the starting vertex and the scaled displacement. -/
def contourPointAddRoute (q i : ℕ) : AddressedGate :=
  if i < F q then .copy ((fractionBinarySchedule q 3 1 2 .mul).width + i)
  else .copy (i - F q)

/-- The resulting record is the exact sum of the starting vertex and the scaled displacement. -/
abbrev fractionContourPointSchedule (q : ℕ) : LayerSchedule :=
  (contourPointProductFrame q).routeInto (gaussianFractionSchedule q .add) (contourPointAddRoute q)

private theorem contourPointDisplacementFrame_read {q : ℕ} (hq : 3 ≤ 2 ^ q) (a b t
    : GaussianFraction) :
    let S := contourDisplacementSchedule q
    let B := contourPointDisplacementFrame q
    let input := gaussianFractionRecordsBits (contourPointOperands a b t)
    (∀ i : Fin (F q), B.contents input B.depth i.val = gaussianFractionRecordBits (b.add a.neg) i) ∧
      (∀ i : Fin (2 * F q), B.contents input B.depth (S.width + i.val) =
        carryInputs (gaussianFractionRecordBits a) (gaussianFractionRecordBits t) i) := by
  intro S B input
  let n := F q
  let A := bitSource (3 * n)
  let f := contourPointOperands a b t
  let x := gaussianFractionRecordBits (q := q) a
  let y := gaussianFractionRecordBits (q := q) b
  let z := gaussianFractionRecordBits (q := q) t
  have first (i : Fin n) : A.contents input 0 i.val = x i := by
    have h := gaussianFractionRecordsBits_block_read (q := q) f (0 : Fin 3) i
    have addr : (0 : Fin 3).val * n + i.val = i.val := by
      change 0 * n + i.val = _; rw [zero_mul, zero_add]
    rw [addr] at h
    exact h
  have hF : F q = 3 * 2 ^ q := rfl
  have readCore : (fun i : Fin S.literalCount => (AddressedGate.copy i.val).eval
      (A.contents input A.depth)) = carryInputs x y := by
    funext i
    have hi : i.val < 2 * n := i.isLt
    unfold carryInputs
    by_cases h : i.val < n
    · rw [dite_eq_left h, AddressedGate.eval]
      exact first ⟨i.val, h⟩
    · rw [dite_eq_right h, AddressedGate.eval]
      let j : Fin n := ⟨i.val - n, by omega⟩
      have eq := gaussianFractionRecordsBits_block_read (q := q) f (1 : Fin 3) j
      have u : (1 : Fin 3).val * F q + j.val = i.val := by
        change 1 * n + (i.val - n) = i.val
        omega
      rw [u] at eq
      exact eq
  have readKeep : (fun i : Fin (2 * n) => (contourPointKeep q i.val).eval
      (A.contents input A.depth)) = carryInputs x z := by
    funext i
    have hi : i.val < 2 * n := i.isLt
    unfold carryInputs contourPointKeep
    by_cases h : i.val < n
    · rw [dite_eq_left h, ite_eq_left h, AddressedGate.eval]
      exact first ⟨i.val, h⟩
    · rw [dite_eq_right h, ite_eq_right h, AddressedGate.eval]
      let j : Fin n := ⟨i.val - n, by omega⟩
      have eq := gaussianFractionRecordsBits_block_read (q := q) f (2 : Fin 3) j
      have u : (2 : Fin 3).val * F q + j.val = F q + i.val := by
        change 2 * n + (i.val - n) = n + i.val
        omega
      rw [u] at eq
      exact eq
  have run := A.routeCarryAlong_contents S (2 * n) AddressedGate.copy (contourPointKeep q) input
  rw [readCore, readKeep] at run
  change B.contents input B.depth = _ at run
  rw [run]
  constructor
  · intro i
    rw [S.carryAlong_core _ _ (i.isLt.trans_le S.resultCount_le), ← S.eval_eq_contents]
    exact contourDisplacementSchedule_eval hq a b i
  · intro i
    exact S.carryAlong_retained _ _ le_rfl i

private theorem contourPointProductFrame_read {q : ℕ} (hq : 3 ≤ 2 ^ q) (a b t : GaussianFraction) :
    let S := fractionBinarySchedule q 3 1 2 .mul
    let B := contourPointProductFrame q
    let input := gaussianFractionRecordsBits (contourPointOperands a b t)
    (∀ i : Fin (F q), B.contents input B.depth i.val =
      gaussianFractionRecordBits (t.mul (b.add a.neg)) i) ∧
      (∀ i : Fin (F q), B.contents input B.depth (S.width + i.val) = gaussianFractionRecordBits
        a i) := by
  intro S B input
  let D := contourDisplacementSchedule q
  let T := contourPointDisplacementFrame q
  let v := b.add a.neg
  let f := contourPointOperands a t v
  obtain ⟨read, keep⟩ := contourPointDisplacementFrame_read hq a b t
  have hF : F q = 3 * 2 ^ q := rfl
  have load : (fun i : Fin S.literalCount => (contourPointProductRoute q i.val).eval
      (T.contents input T.depth)) = gaussianFractionRecordsBits f := by
    funext i
    obtain ⟨slot, j, h⟩ := exists_block_address i
    have hj : j.val < 3 * 2 ^ q := j.isLt
    have h' : i.val = slot.val * (3 * 2 ^ q) + j.val := h
    have hs := slot.isLt
    let x : Fin (3 * F q) := ⟨slot.val * F q + j.val, block_address_lt slot j⟩
    have e : i = x := Fin.ext h
    have g := gaussianFractionRecordsBits_block_read (q := q) f slot j
    change (bitSource (3 * F q)).contents (gaussianFractionRecordsBits f) 0 x.val = _ at g
    rw [bitSource_contents] at g
    have g' : gaussianFractionRecordsBits f i = gaussianFractionRecordBits (f slot) j := by
      rw [e]; exact g
    rw [g']
    unfold contourPointProductRoute
    by_cases h₀ : slot.val = 0
    · have ii : i.val = j.val := by rw [h', h₀, zero_mul, zero_add]
      rw [ite_eq_left (show i.val < 2 * F q by omega), AddressedGate.eval]
      have val := keep ⟨i.val, by omega⟩
      unfold carryInputs at val
      rw [dite_eq_left (show i.val < 3 * 2 ^ q by omega)] at val
      refine val.trans ?_
      have fs : f slot = a := by simp [f, contourPointOperands, h₀]
      rw [fs]
      congr 1
      exact Fin.ext (by change i.val = j.val; omega)
    · by_cases h₁ : slot.val = 1
      · have ii : i.val = 3 * 2 ^ q + j.val := by rw [h', h₁, one_mul]
        rw [ite_eq_left (show i.val < 2 * F q by omega), AddressedGate.eval]
        have val := keep ⟨i.val, by omega⟩
        unfold carryInputs at val
        rw [dite_eq_right (show ¬ i.val < 3 * 2 ^ q by omega)] at val
        refine val.trans ?_
        have fs : f slot = t := by simp [f, contourPointOperands, h₁]
        rw [fs]
        congr 1
        exact Fin.ext (by change i.val - 3 * 2 ^ q = j.val; omega)
      · have h₂ : slot.val = 2 := by omega
        have ii : i.val = 2 * (3 * 2 ^ q) + j.val := by rw [h', h₂]
        rw [ite_eq_right (show ¬ i.val < 2 * F q by omega), AddressedGate.eval]
        have val := read ⟨i.val - 2 * F q, by omega⟩
        refine val.trans ?_
        have fs : f slot = v := by simp [f, contourPointOperands, h₀, h₁]
        rw [fs]
        congr 1
        exact Fin.ext (by change i.val - 2 * (3 * 2 ^ q) = j.val; omega)
  have held : (fun i : Fin (F q) =>
      (AddressedGate.copy (D.width + i.val)).eval (T.contents input T.depth)) =
      gaussianFractionRecordBits a := by
    funext i
    have hi : i.val < 3 * 2 ^ q := i.isLt
    have val := keep ⟨i.val, by omega⟩
    unfold carryInputs at val
    rw [dite_eq_left hi] at val
    exact val
  rw [LayerSchedule.routeCarryAlong_contents, load, held]
  constructor
  · intro i
    rw [S.carryAlong_core _ _ (i.isLt.trans_le S.resultCount_le), ← S.eval_eq_contents]
    exact fractionBinarySchedule_eval hq f 1 2 .mul (fun e => by cases e) i
  · intro i
    exact S.carryAlong_retained _ _ le_rfl i

/-- The packed contour point agrees with its exact affine formula. -/
theorem fractionContourPointSchedule_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) (a b t : GaussianFraction)
    (i : Fin (F q)) :
    (fractionContourPointSchedule q).circuit.eval (gaussianFractionRecordsBits (contourPointOperands
      a b t)) i =
      gaussianFractionRecordBits (fractionContourPoint a b t) i := by
  let S := fractionBinarySchedule q 3 1 2 .mul
  let B := contourPointProductFrame q
  let G := gaussianFractionSchedule q .add
  let input := gaussianFractionRecordsBits (q := q) (contourPointOperands a b t)
  obtain ⟨read, keep⟩ := contourPointProductFrame_read hq a b t
  let v := t.mul (b.add a.neg)
  have eq : (fun k : Fin G.literalCount => (contourPointAddRoute q k.val).eval (B.contents
    input B.depth)) =
      binaryBitInputs (gaussianFractionLiteralCount q .add) (gaussianFractionRecordBits a)
        (gaussianFractionRecordBits v) := by
    funext k
    simp only [contourPointAddRoute, binaryBitInputs, carryInputs, Fin.val_cast]
    by_cases h : k.val < F q
    · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
      exact keep ⟨k.val,h⟩
    · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
      exact read ⟨k.val - F q, by
        have hv : k.val < 2 * (3 * 2 ^ q) := (k.cast (gaussianFractionLiteralCount q .add)).isLt
        have hF : F q = 3 * 2 ^ q := rfl
        omega⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change G.contents _ G.depth i.val = _
  rw [eq, ← G.eval_eq_contents]
  exact gaussianFractionRecord_eval hq .add a v (fun h => by cases h) i

/-- The point calculation has compact descriptions for its three retained fraction records. -/
theorem fractionContourPointDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => fractionContourPointSchedule (q x)) := by
  let c := DirectoryNat.constant
  let f := (c 3).mul (DirectoryNat.twoPow hq)
  let S := contourDisplacementDirectory hq
  have B : LayerDirectory (fun x => contourPointDisplacementFrame (q x)) := by
    apply (LayerDirectory.source ((c 3).mul f)).routeCarryAlong S ((c 2).mul f)
    · intro shape layer wire hs _ hw
      exact .copy hw
    · intro shape layer wire hs _ hw
      let w := f.comp hs
      exact .branch (hw.lt w) (.copy hw) (.copy (w.add hw))
  let C := fractionBinaryDirectory hq (c 3) (c 1) (c 2) .mul
  have T : LayerDirectory (fun x => contourPointProductFrame (q x)) := by
    apply B.routeCarryAlong C f
    · intro shape layer wire hs _ hw
      let w := ((c 2).mul f).comp hs
      let z := S.width.comp hs
      exact .branch (hw.lt w) (.copy (z.add hw)) (.copy (hw.sub w))
    · intro shape layer wire hs _ hw
      exact .copy ((S.width.comp hs).add hw)
  apply T.routeInto (gaussianFractionDirectory hq .add)
  intro shape layer wire hs _ hw
  let w := f.comp hs
  exact .branch (hw.lt w) (.copy ((C.width.comp hs).add hw)) (.copy (hw.sub w))

end RelativizedClasses