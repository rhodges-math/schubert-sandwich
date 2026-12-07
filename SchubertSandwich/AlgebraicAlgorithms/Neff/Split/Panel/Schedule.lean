import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.TermSum
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.JetSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourDisplacementSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.PanelGuard

/-! # The exact rational arithmetic of one Neff contour panel -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev W (q : ℕ) := scaledPolynomialRecordWidth q
private abbrev F (q : ℕ) := 3 * 2 ^ q
private abbrev H (q : ℕ) := 2 * W q + F q

/-- Place the right endpoint immediately after the left endpoint used for both shifts. -/
noncomputable def fractionPanelInputs {q : ℕ} (p r : GaussianScaledPolynomial) (left right
    : GaussianFraction) :
    Fin (H q + F q) → Bool :=
  (bitSource (H q)).carryInputs (panelShiftInputs p r left) (gaussianFractionRecordBits right)

/-- The Taylor jet reads the input prefix that ends at the left endpoint. -/
abbrev fractionPanelJetArm (q pDegree rDegree order : ℕ) : LayerSchedule :=
  (bitSource (H q + F q)).routeInto (panelJetSchedule q pDegree rDegree order) AddressedGate.copy

/-- The displacement arm reads both consecutive endpoint records. -/
abbrev fractionPanelStepArm (q : ℕ) : LayerSchedule :=
  (bitSource (H q + F q)).routeInto (contourDisplacementSchedule q) (fun j => .copy (2 * W q + j))

/-- Form the jet and displacement in parallel before the integrated coefficient sum. -/
abbrev fractionTaylorPanelSchedule (q depth pDegree rDegree order : ℕ) : LayerSchedule :=
  ((fractionPanelJetArm q pDegree rDegree order).parallelPair (fractionPanelStepArm q)).routeInto
    (panelTermSumSchedule q depth order) AddressedGate.copy

private theorem fractionPanelJetArm_eval {q pDegree rDegree order : ℕ} (hq : 2 ≤ q)
    (hp : pDegree < taylorBankHalf q) (hr : rDegree < taylorBankHalf q)
    (ho : order < taylorBankHalf q) (hproduct : order * rDegree < taylorBankHalf q)
    (p r : GaussianScaledPolynomial) (left right : GaussianFraction)
    (hp' : p.numerator.natDegree ≤ pDegree) (hr' : r.numerator.natDegree ≤ rDegree)
    (hn : r.value.eval left.value ≠ 0) (i : Fin (W q)) :
    (fractionPanelJetArm q pDegree rDegree order).circuit.eval (fractionPanelInputs p r
      left right) i =
      scaledPolynomialRecordBits (GaussianScaledPolynomial.panelJet p r left pDegree rDegree
        order) i := by
  let J := panelJetSchedule q pDegree rDegree order
  let A := bitSource (H q + F q)
  let L := panelShiftInputs (q := q) p r left
  let R := gaussianFractionRecordBits (q := q) right
  let input := fractionPanelInputs (q := q) p r left right
  have load : (fun j : Fin J.literalCount => (AddressedGate.copy j.val).eval (A.contents
    input 0)) = L :=
    funext (bitSource_append_first L R)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change J.contents _ J.depth i.val = _
  rw [load, ← J.eval_eq_contents]
  exact panelJetSchedule_eval hq hp hr ho hproduct p r left hp' hr' (taylorDenominatorWord_pos
    left hr' hn) i

private theorem fractionPanelStepArm_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) (p r : GaussianScaledPolynomial)
    (left right : GaussianFraction) (i : Fin (F q)) :
    (fractionPanelStepArm q).circuit.eval (fractionPanelInputs p r left right) i =
      gaussianFractionRecordBits (right.add left.neg) i := by
  let D := contourDisplacementSchedule q
  let A := bitSource (H q + F q)
  let L := panelShiftInputs (q := q) p r left
  let X := gaussianFractionRecordBits (q := q) left
  let Y := gaussianFractionRecordBits (q := q) right
  let input := fractionPanelInputs (q := q) p r left right
  have load : (fun j : Fin D.literalCount => (AddressedGate.copy (2 * W q + j.val)).eval
      (A.contents input 0)) = carryInputs X Y := by
    funext j
    unfold carryInputs AddressedGate.eval
    by_cases hj : j.val < F q
    · rw [dite_eq_left hj]
      let b : Fin (H q) := ⟨2 * W q + j.val, Nat.add_lt_add_left hj _⟩
      have hb := bitSource_append_first L Y b
      have h2 := bitSource_append_second (panelPolynomialPair (q := q) p r) X ⟨j.val, hj⟩
      change A.contents input 0 b.val = X ⟨j.val, hj⟩
      exact hb.trans ((bitSource_contents L b).symm.trans h2)
    · rw [dite_eq_right hj]
      let b : Fin (F q) := ⟨j.val - F q, by have v : j.val < 2 * F q := j.isLt; omega⟩
      have e : 2 * W q + j.val = H q + b.val := by change _ = 2 * W q + F q + (j.val - F q); omega
      rw [e]
      exact bitSource_append_second L Y b
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change D.contents _ D.depth i.val = _
  rw [load, ← D.eval_eq_contents]
  exact contourDisplacementSchedule_eval hq left right i

/-- A panel bit agrees with the exact denominator-cleared quadrature formula. -/
theorem fractionTaylorPanelSchedule_eval {q depth pDegree rDegree order : ℕ} (hq : 2 ≤ q)
    (hd : depth ≤ q) (hc : order + 1 ≤ 2 ^ depth)
    (hp : pDegree < taylorBankHalf q) (hr : rDegree < taylorBankHalf q)
    (ho : order < taylorBankHalf q) (hproduct : order * rDegree < taylorBankHalf q)
    (p r : GaussianScaledPolynomial) (left right : GaussianFraction)
    (hp' : p.numerator.natDegree ≤ pDegree) (hr' : r.numerator.natDegree ≤ rDegree)
    (hn : r.value.eval left.value ≠ 0) (i : Fin (F q)) :
    (fractionTaylorPanelSchedule q depth pDegree rDegree order).circuit.eval (fractionPanelInputs p
      r left right) i =
      gaussianFractionRecordBits (fractionTaylorPanel p r left right pDegree rDegree order) i := by
  let J := fractionPanelJetArm q pDegree rDegree order
  let D := fractionPanelStepArm q
  let B := J.parallelPair D
  let S := panelTermSumSchedule q depth order
  let input := fractionPanelInputs (q := q) p r left right
  let jet := GaussianScaledPolynomial.panelJet p r left pDegree rDegree order
  let step := right.add left.neg
  let jetBits := scaledPolynomialRecordBits (q := q) jet
  let stepBits := gaussianFractionRecordBits (q := q) step
  have hthree : 3 ≤ 2 ^ q :=
    (by decide : 3 ≤ 2 ^ (2 : ℕ)).trans (Nat.pow_le_pow_right (by decide) hq)
  have load : (fun j : Fin S.literalCount => (AddressedGate.copy j.val).eval (B.contents
    input B.depth)) =
      panelTermInputs jet step := by
    funext j
    rw [AddressedGate.eval]
    change B.contents input B.depth j.val = (bitSource (W q)).carryInputs jetBits stepBits j
    unfold LayerSchedule.carryInputs
    by_cases hj : j.val < W q
    · rw [dite_eq_left hj]
      let k : Fin (W q) := ⟨j.val, hj⟩
      have e := LayerSchedule.parallelPair_left (a := J) (b := D) rfl input k
      rw [LayerSchedule.eval_eq_contents] at e
      rw [bitSource_contents jetBits k]
      exact e.trans (fractionPanelJetArm_eval hq hp hr ho hproduct p r left right hp' hr' hn k)
    · rw [dite_eq_right hj]
      let k : Fin (F q) := ⟨j.val - W q, by have he : j.val < W q + F q := j.isLt; omega⟩
      have e := LayerSchedule.parallelPair_right (a := J) (b := D) rfl input k
      rw [LayerSchedule.eval_eq_contents] at e
      have addr : j.val = W q + k.val := by change _ = W q + (j.val - W q); omega
      exact (congrArg (B.contents input B.depth) addr).trans (e.trans (fractionPanelStepArm_eval
        hthree p r left right k))
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change S.contents _ S.depth i.val = _
  rw [load, ← S.eval_eq_contents]
  exact panelTermSumSchedule_eval hthree hd hc jet step i

/-- The panel descriptor combines the jet, displacement and fixed-grid index sums. -/
theorem fractionTaylorPanelDirectory {q depth pDegree rDegree order : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn depth) (hp : DirectoryNat pDegree) (hr : DirectoryNat rDegree)
    (ho : DirectoryNat order) : LayerDirectory (fun x => fractionTaylorPanelSchedule
      (q x) (depth x) (pDegree x) (rDegree x) (order x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let w := ((c 2).mul (n.mul n)).add n
  let f := (c 3).mul n
  let h := ((c 2).mul w).add f
  let S := LayerDirectory.source (h.add f)
  let J := S.routeInto (panelJetDirectory hq hp hr ho) (route := fun _ => AddressedGate.copy)
    (fun {_shape _layer _wire} _ _ a => DirectoryGate.copy a)
  let D := S.routeInto (contourDisplacementDirectory hq)
    (route := fun x i => .copy (2 * W (q x) + i))
    (fun {_shape _layer _wire} hs _ a => DirectoryGate.copy (((c 2).mul (w.comp hs)).add a))
  exact (J.parallelPair D).routeInto (panelTermSumDirectory hq ht ho) (fun {_shape _layer _wire}
    _ _ a => .copy a)

end RelativizedClasses