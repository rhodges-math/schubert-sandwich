import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Contours.IntegerContourVariation
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourDisplacementSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.HomogeneousComposeSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Arithmetic.ScaledPolynomialProductArm
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.BitSourcePair

/-! # Tests layer: the record of a contour side `q(a + t (b - a))`

From the node record and two endpoint fraction records, compute the record of
`integerContourLine p a b degree` (exactly, no overflow hypothesis), whose numerator planes are the
integer component pair `remainderPairBits realPart imagPart` read by the Sturm and gcd schedules.

Input layout (`lineTestInputs p a b`): node record (`W q` bits), then `a` and `b` (`F q` bits each).
-/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q
private abbrev W (q : ℕ) := scaledPolynomialRecordWidth q

/-- `[a, b] ↦ [a, b + (-a)]`. -/
abbrev lineDirectionFrame (q : ℕ) : LayerSchedule :=
  let A := bitSource (2 * F q)
  (A.routeInto (bitSource (F q)) AddressedGate.copy).parallelPair
    (A.routeInto (contourDisplacementSchedule q) AddressedGate.copy)

/-- `[a, b] ↦` record of `affinePolynomial a (b.add a.neg)`. -/
abbrev lineAffineSchedule (q : ℕ) : LayerSchedule :=
  (lineDirectionFrame q).routeInto (affinePolynomialSchedule q) AddressedGate.copy

/-- Node record, then the two endpoints. -/
noncomputable def lineTestInputs {q : ℕ} (p : GaussianScaledPolynomial) (a b : GaussianFraction) :
    Fin (W q + 2 * F q) → Bool :=
  (bitSource (W q)).carryInputs (scaledPolynomialRecordBits p)
    (carryInputs (gaussianFractionRecordBits a) (gaussianFractionRecordBits b))

/-- `[p, a, b] ↦ [p, affine side]`. -/
abbrev lineRecordFrame (q : ℕ) : LayerSchedule :=
  let A := bitSource (W q + 2 * F q)
  (A.routeInto (bitSource (W q)) AddressedGate.copy).parallelPair
    (A.routeInto (lineAffineSchedule q) (fun i => .copy (W q + i)))

/-- `[p, a, b] ↦` record of `integerContourLine p a b degree`. -/
abbrev lineRecordSchedule (q degree : ℕ) : LayerSchedule :=
  (lineRecordFrame q).routeInto (homogeneousComposeSchedule q degree) AddressedGate.copy

private theorem lineDirectionFrame_load {q : ℕ} (hq : 3 ≤ 2 ^ q) (a b : GaussianFraction) :
    let S := lineDirectionFrame q
    let input := carryInputs (gaussianFractionRecordBits (q := q) a) (gaussianFractionRecordBits b)
    (fun i : Fin (2 * F q) => S.contents input S.depth i.val) =
      carryInputs (gaussianFractionRecordBits a) (gaussianFractionRecordBits (b.add a.neg)) := by
  intro S input
  let A := bitSource (2 * F q)
  let B := contourDisplacementSchedule q
  let R := A.routeInto (bitSource (F q)) AddressedGate.copy
  let L := A.routeInto B AddressedGate.copy
  let X := gaussianFractionRecordBits (q := q) a
  let Y := gaussianFractionRecordBits (q := q) b
  apply LayerSchedule.parallelPair_load (A := R) (B := L) rfl rfl input
  · intro i
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
      AddressedGate.eval]
    exact bitSource_carryInputs_first X Y i
  · intro i
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
    have hInput : input ∘ Fin.cast (show L.literalCount = R.literalCount from rfl) = input :=
      funext (fun k => congrArg input (Fin.ext rfl))
    have load : (fun j : Fin B.literalCount => (AddressedGate.copy j.val).eval (A.contents
      input 0)) =
        input := funext (fun j => bitSource_contents input j)
    simp only [hInput]
    change B.contents (fun j : Fin B.literalCount => (AddressedGate.copy j.val).eval
      (A.contents input 0))
      B.depth i.val = _
    rw [load, ← B.eval_eq_contents]
    exact contourDisplacementSchedule_eval hq a b i

/-- The affine side record. -/
theorem lineAffineSchedule_eval {q : ℕ} (hq : 5 ≤ 2 ^ q) (a b : GaussianFraction) (i : Fin (W q)) :
    (lineAffineSchedule q).circuit.eval
      (carryInputs (gaussianFractionRecordBits a) (gaussianFractionRecordBits b)) i =
      scaledPolynomialRecordBits (GaussianScaledPolynomial.affinePolynomial a (b.add a.neg)) i := by
  let B := affinePolynomialSchedule q
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change B.contents _ B.depth i.val = _
  have load := lineDirectionFrame_load (q := q) (by omega) a b
  have pack : (fun j : Fin B.literalCount => (AddressedGate.copy j.val).eval ((lineDirectionFrame
    q).contents
      (carryInputs (gaussianFractionRecordBits a) (gaussianFractionRecordBits b))
      (lineDirectionFrame q).depth)) =
      binaryBitInputs (gaussianFractionLiteralCount q .mul) (gaussianFractionRecordBits a)
        (gaussianFractionRecordBits (b.add a.neg)) :=
    funext (fun j => congrFun load (j.cast (gaussianFractionLiteralCount q .mul)))
  rw [pack, ← B.eval_eq_contents]
  exact affinePolynomialSchedule_eval hq a (b.add a.neg) i

private theorem lineRecordFrame_load {q : ℕ} (hq : 5 ≤ 2 ^ q) (p : GaussianScaledPolynomial)
    (a b : GaussianFraction) :
    let S := lineRecordFrame q
    (fun i : Fin (2 * W q) => S.contents (lineTestInputs p a b) S.depth i.val) =
      carryInputs (scaledPolynomialRecordBits p)
        (scaledPolynomialRecordBits (GaussianScaledPolynomial.affinePolynomial a (b.add
          a.neg))) := by
  intro S
  let input := lineTestInputs (q := q) p a b
  let A := bitSource (W q + 2 * F q)
  let B := lineAffineSchedule q
  let R := A.routeInto (bitSource (W q)) AddressedGate.copy
  let L := A.routeInto B (fun i => .copy (W q + i))
  let P := scaledPolynomialRecordBits (q := q) p
  let E := carryInputs (gaussianFractionRecordBits (q := q) a) (gaussianFractionRecordBits b)
  apply LayerSchedule.parallelPair_load (A := R) (B := L) rfl rfl input
  · intro i
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
      AddressedGate.eval]
    exact bitSource_append_first P E i
  · intro i
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
    have hInput : input ∘ Fin.cast (show L.literalCount = R.literalCount from rfl) = input :=
      funext (fun k => congrArg input (Fin.ext rfl))
    have load : (fun j : Fin B.literalCount => (AddressedGate.copy (W q + j.val)).eval
      (A.contents input 0)) =
        E := funext (fun j => bitSource_append_second P E j)
    simp only [hInput]
    change B.contents (fun j : Fin B.literalCount => (AddressedGate.copy (W q + j.val)).eval
      (A.contents input 0)) B.depth i.val = _
    rw [load, ← B.eval_eq_contents]
    exact lineAffineSchedule_eval hq a b i

/-- The side record is exact (modular words, no overflow hypothesis). -/
theorem lineRecordSchedule_contents {q degree : ℕ} (hq : 3 ≤ q) (hd : degree < taylorBankHalf q)
    (p : GaussianScaledPolynomial) (a b : GaussianFraction) (i : Fin (W q)) :
    let S := lineRecordSchedule q degree
    S.contents (lineTestInputs p a b) S.depth i.val =
      scaledPolynomialRecordBits (integerContourLine p a b degree) i := by
  intro S
  let B := homogeneousComposeSchedule q degree
  have h5 : 5 ≤ 2 ^ q := (show 5 ≤ 2 ^ 3 by decide).trans (Nat.pow_le_pow_right (by decide) hq)
  have hq2 : 2 ≤ q := by omega
  change ((lineRecordFrame q).routeInto B AddressedGate.copy).contents _ _ i.val = _
  rw [LayerSchedule.routeInto_contents]
  have load := lineRecordFrame_load h5 p a b
  have pack : (fun j : Fin B.literalCount => (AddressedGate.copy j.val).eval ((lineRecordFrame
    q).contents
      (lineTestInputs p a b) (lineRecordFrame q).depth)) =
      homogeneousComposeInputs p (GaussianScaledPolynomial.affinePolynomial a (b.add a.neg)) :=
    funext (fun j => congrFun load ⟨j.val, j.isLt⟩)
  rw [pack, ← B.eval_eq_contents]
  have hA : degree * (GaussianScaledPolynomial.affinePolynomial a (b.add a.neg)).numerator.natDegree
    <
      taylorBankHalf q :=
    (Nat.mul_le_mul_left degree (GaussianScaledPolynomial.affinePolynomial_degree_le a _)).trans_lt
      (by rw [mul_one]; exact hd)
  exact homogeneousComposeSchedule_eval hq2 hd p _ hA i

/-- The numerator planes of the side record are the integer component pair. -/
theorem lineRecordSchedule_components {q degree : ℕ} (hq : 3 ≤ q) (hd : degree < taylorBankHalf q)
    (p : GaussianScaledPolynomial) (a b : GaussianFraction) (i : Fin (gaussianCoefficientCapacity
      q)) :
    let S := lineRecordSchedule q degree
    let L := integerContourLine p a b degree
    S.contents (lineTestInputs p a b) S.depth i.val =
      remainderPairBits (q := q) (L.integerComponentNumerator false degree)
        (L.integerComponentNumerator true degree) i := by
  intro S L
  have h := lineRecordSchedule_contents hq hd p a b (i.castLE (Nat.le_add_right _ _))
  rw [Fin.val_castLE] at h
  rw [h, scaledPolynomialRecordBits, polynomialWithDenominatorBits_numerator,
    gaussianPolynomialBits_integerComponents L (integerContourLine_degree a b degree)]

/-! ## Uniformity -/

/-- The frame containing the parameterized line's direction has a uniform directory. -/
theorem lineDirectionFrameDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => lineDirectionFrame (q x)) := by
  let c := DirectoryNat.constant
  let f := (c 3).mul (DirectoryNat.twoPow hq)
  let A := LayerDirectory.source ((c 2).mul f)
  let R := A.routeInto (LayerDirectory.source f) (route := fun _ => AddressedGate.copy)
    (fun {_shape _layer _wire} _ _ hw => DirectoryGate.copy hw)
  let L := A.routeInto (contourDisplacementDirectory hq) (route := fun _ => AddressedGate.copy)
    (fun {_shape _layer _wire} _ _ hw => DirectoryGate.copy hw)
  exact R.parallelPair L

/-- The line's affine substitution schedule has a uniform directory. -/
theorem lineAffineScheduleDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => lineAffineSchedule (q x)) :=
  (lineDirectionFrameDirectory hq).routeInto (affinePolynomialDirectory hq)
    (fun {_shape _layer _wire} _ _ hw => .copy hw)

/-- The polynomial record along the line has a uniform directory from its degree. -/
theorem lineRecordScheduleDirectory {q degree : List Bool → ℕ} (hq : UnaryFn q)
    (hd : DirectoryNat degree) :
    LayerDirectory (fun x => lineRecordSchedule (q x) (degree x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let f := (c 3).mul n
  let w := (((c 2).mul (n.mul n)).add n)
  let A := LayerDirectory.source (w.add ((c 2).mul f))
  let R := A.routeInto (LayerDirectory.source w) (route := fun _ => AddressedGate.copy)
    (fun {_shape _layer _wire} _ _ hw => DirectoryGate.copy hw)
  let L := A.routeInto (lineAffineScheduleDirectory hq)
    (route := fun x i => .copy (scaledPolynomialRecordWidth (q x) + i))
    (fun {_shape _layer _wire} hs _ hw => DirectoryGate.copy ((w.comp hs).add hw))
  exact (R.parallelPair L).routeInto (homogeneousComposeDirectory hq hd)
    (fun {_shape _layer _wire} _ _ hw => .copy hw)

end RelativizedClasses
