import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourPanelEndpoints
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Panel.Schedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.Helpers

/-! # Taylor panels on a rational contour side -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q
private abbrev W (q : ℕ) := scaledPolynomialRecordWidth q
private abbrev H (q : ℕ) := 2 * W q + 2 * F q

/-- The side packet contains two polynomials and the two fixed side vertices. -/
noncomputable def contourSideInputs {q : ℕ} (p r : GaussianScaledPolynomial) (a b
    : GaussianFraction) :
    Fin (H q) → Bool :=
  (bitSource (2 * W q)).carryInputs (panelPolynomialPair p r)
    (carryInputs (gaussianFractionRecordBits a) (gaussianFractionRecordBits b))

/-- The fixed polynomials are forwarded through an independent arm. -/
abbrev contourSidePolynomialArm (q : ℕ) : LayerSchedule :=
  (bitSource (H q)).routeInto (bitSource (2 * W q)) AddressedGate.copy

/-- Read the two vertices and compute one chosen endpoint of a Taylor panel. -/
abbrev contourSidePointArm (q : ℕ) (parameter : LayerSchedule) : LayerSchedule :=
  (bitSource (H q)).routeInto (contourParameterizedPoint q parameter) (fun i => .copy (2 * W q + i))

/-- Each arm computes one endpoint, then forwards both with the fixed polynomials. -/
abbrev contourSidePanelFrame (q : ℕ) (first last : LayerSchedule) : LayerSchedule :=
  (contourSidePolynomialArm q).parallelPair
    ((contourSidePointArm q first).parallelPair (contourSidePointArm q last))

/-- The jet and the exact integral receive the panel's independently computed endpoints. -/
abbrev contourSidePanelSchedule (q depth pDegree rDegree order : ℕ) (first last : LayerSchedule)
    : LayerSchedule :=
  (contourSidePanelFrame q first last).routeInto
    (fractionTaylorPanelSchedule q depth pDegree rDegree order) AddressedGate.copy

private theorem contourSidePolynomialArm_eval {q : ℕ} (p r : GaussianScaledPolynomial)
    (a b : GaussianFraction) (i : Fin (2 * W q)) :
    (contourSidePolynomialArm q).circuit.eval (contourSideInputs p r a b) i =
      panelPolynomialPair p r i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    AddressedGate.eval]
  exact bitSource_append_first (panelPolynomialPair p r) (carryInputs _ _) i

private theorem contourSidePointArm_eval {q : ℕ} (hq : 3 ≤ 2 ^ q) {P : LayerSchedule}
    (hL : P.literalCount = 0) (hR : P.resultCount = F q)
    (p r : GaussianScaledPolynomial) (a b t : GaussianFraction)
    (hp : ∀ j : Fin (F q), P.circuit.eval (fun k => (Fin.elim0 (k.cast hL) : Bool))
      (j.cast hR.symm) = gaussianFractionRecordBits t j) (i : Fin (F q)) :
    (contourSidePointArm q P).circuit.eval (contourSideInputs p r a b) i =
      gaussianFractionRecordBits (fractionContourPoint a b t) i := by
  let T := contourParameterizedPoint q P
  let input := contourSideInputs (q := q) p r a b
  let vertices := carryInputs (gaussianFractionRecordBits (q := q) a) (gaussianFractionRecordBits b)
  have pipe : (fun j : Fin T.literalCount => (AddressedGate.copy (2 * W q + j.val)).eval
      ((bitSource (H q)).contents input 0)) = vertices := by
    funext j
    exact bitSource_append_second (panelPolynomialPair p r) vertices j
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change T.contents _ T.depth i.val = _
  rw [pipe, ← T.eval_eq_contents]
  exact contourParameterizedPoint_eval hq hL hR a b t hp i

private theorem contourSidePanelFrame_load {q : ℕ} (hq : 3 ≤ 2 ^ q)
    {P R : LayerSchedule} (hPL : P.literalCount = 0) (hPR : P.resultCount = F q)
    (hRL : R.literalCount = 0) (hRR : R.resultCount = F q)
    (p r : GaussianScaledPolynomial) (a b t u : GaussianFraction)
    (hp : ∀ j : Fin (F q), P.circuit.eval (fun k => (Fin.elim0 (k.cast hPL) : Bool))
      (j.cast hPR.symm) = gaussianFractionRecordBits t j)
    (hr : ∀ j : Fin (F q), R.circuit.eval (fun k => (Fin.elim0 (k.cast hRL) : Bool))
      (j.cast hRR.symm) = gaussianFractionRecordBits u j)
    (i : Fin ((2 * W q + F q) + F q)) :
    let T := contourSidePanelFrame q P R
    T.contents (contourSideInputs p r a b) T.depth i.val =
      fractionPanelInputs p r (fractionContourPoint a b t) (fractionContourPoint a b u) i := by
  intro T
  let A := contourSidePolynomialArm q
  let P' := contourSidePointArm q P
  let R' := contourSidePointArm q R
  let B := P'.parallelPair R'
  let input := contourSideInputs (q := q) p r a b
  let polys := panelPolynomialPair (q := q) p r
  let left := gaussianFractionRecordBits (q := q) (fractionContourPoint a b t)
  let right := gaussianFractionRecordBits (q := q) (fractionContourPoint a b u)
  have parallel := LayerSchedule.parallelPair_load (A := P') (B := R') rfl rfl input left right
    (contourSidePointArm_eval hq hPL hPR p r a b t hp) (contourSidePointArm_eval hq hRL hRR
      p r a b u hr)
  have merged := LayerSchedule.parallelPair_append (A := A) (B := B) rfl input polys
    (fun j => carryInputs left right (j.cast (by change F q + F q = 2 * F q; omega)))
    (contourSidePolynomialArm_eval p r a b)
    (fun j => ((B.eval_eq_contents input j).trans (congrFun parallel (j.cast (by
      change F q + F q = 2 * F q; omega)))))
  have e : ((2 * W q + F q) + F q) = A.resultCount + B.resultCount := by
    change _ = 2 * W q + (F q + F q)
    omega
  refine (congrFun merged (i.cast e)).trans ?_
  have hyz : ∀ k : Fin (F q + F q), carryInputs left right
      (k.cast (by show 3 * 2 ^ q + 3 * 2 ^ q = 2 * (3 * 2 ^ q); omega)) =
      (bitSource (F q)).carryInputs left right k := by
    intro k
    by_cases hk : k.val < F q
    · rw [bitSource_carryInputs_lt left right k hk]
      simp only [carryInputs, Fin.val_cast]
      rw [dite_eq_left (show k.val < 3 * 2 ^ q from hk)]
    · rw [bitSource_carryInputs_ge left right k hk]
      simp only [carryInputs, Fin.val_cast]
      rw [dite_eq_right (show ¬ k.val < 3 * 2 ^ q from hk)]
  exact carryInputs_assoc (a := 2 * W q) (b := F q) (c := F q) polys left right _ hyz
    (i.cast e) i rfl

/-- Two exact parameter words determine the exact denominator-cleared integral of their panel. -/
theorem contourSidePanelSchedule_eval {q depth pDegree rDegree order : ℕ} (hq : 2 ≤ q)
    (hd : depth ≤ q) (hc : order + 1 ≤ 2 ^ depth)
    (hp : pDegree < taylorBankHalf q) (hr : rDegree < taylorBankHalf q)
    (ho : order < taylorBankHalf q) (hproduct : order * rDegree < taylorBankHalf q)
    (p r : GaussianScaledPolynomial) (a b t u : GaussianFraction)
    (hp' : p.numerator.natDegree ≤ pDegree) (hr' : r.numerator.natDegree ≤ rDegree)
    (hn : r.value.eval (fractionContourPoint a b t).value ≠ 0)
    {P R : LayerSchedule} (hPL : P.literalCount = 0) (hPR : P.resultCount = F q)
    (hRL : R.literalCount = 0) (hRR : R.resultCount = F q)
    (ht : ∀ j : Fin (F q), P.circuit.eval (fun k => (Fin.elim0 (k.cast hPL) : Bool))
      (j.cast hPR.symm) = gaussianFractionRecordBits t j)
    (hu : ∀ j : Fin (F q), R.circuit.eval (fun k => (Fin.elim0 (k.cast hRL) : Bool))
      (j.cast hRR.symm) = gaussianFractionRecordBits u j) (i : Fin (F q)) :
    (contourSidePanelSchedule q depth pDegree rDegree order P R).circuit.eval (contourSideInputs
      p r a b) i =
      gaussianFractionRecordBits (fractionTaylorPanel p r (fractionContourPoint a b t)
        (fractionContourPoint a b u) pDegree rDegree order) i := by
  let S := fractionTaylorPanelSchedule q depth pDegree rDegree order
  let B := contourSidePanelFrame q P R
  have hq' : 3 ≤ 2 ^ q := (by decide : 3 ≤ 2 ^ (2 : ℕ)).trans (Nat.pow_le_pow_right (by decide) hq)
  have load : (fun j : Fin S.literalCount => (AddressedGate.copy j.val).eval
      (B.contents (contourSideInputs p r a b) B.depth)) =
      fractionPanelInputs p r (fractionContourPoint a b t) (fractionContourPoint a b u) := by
    have hS : S.literalCount = (2 * W q + F q) + F q := rfl
    funext j
    rw [AddressedGate.eval]
    exact contourSidePanelFrame_load hq' hPL hPR hRL hRR p r a b t u ht hu (j.cast hS)
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change S.contents _ S.depth i.val = _
  rw [load, ← S.eval_eq_contents]
  exact fractionTaylorPanelSchedule_eval hq hd hc hp hr ho hproduct p r _ _ hp' hr' hn i

/-- The panel directory composes the two independently specified parameter generators. -/
theorem contourSidePanelDirectory {q depth pDegree rDegree order : List Bool → ℕ}
    (hq : UnaryFn q) (ht : UnaryFn depth) (hp : DirectoryNat pDegree) (hr : DirectoryNat rDegree)
    (ho : DirectoryNat order) {P R : List Bool → LayerSchedule} (hP : LayerDirectory P)
      (hR : LayerDirectory R) :
    LayerDirectory (fun x => contourSidePanelSchedule (q x) (depth x) (pDegree x) (rDegree x)
      (order x) (P x) (R x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let f := (c 3).mul n
  let w := ((c 2).mul (n.mul n)).add n
  let h := ((c 2).mul w).add ((c 2).mul f)
  have S : LayerDirectory (fun x => bitSource (H (q x))) := LayerDirectory.source h
  have A : LayerDirectory (fun x => contourSidePolynomialArm (q x)) :=
    S.routeInto (LayerDirectory.source ((c 2).mul w)) (route := fun _ => AddressedGate.copy)
      (fun {_shape _layer _wire} _ _ i => DirectoryGate.copy i)
  have B : LayerDirectory (fun x => contourSidePointArm (q x) (P x)) :=
    S.routeInto (contourParameterizedPointDirectory hq hP)
      (route := fun x i => .copy (2 * W (q x) + i))
      (fun {_shape _layer _wire} hx _ i => DirectoryGate.copy (((c 2).mul (w.comp hx)).add i))
  have C : LayerDirectory (fun x => contourSidePointArm (q x) (R x)) :=
    S.routeInto (contourParameterizedPointDirectory hq hR)
      (route := fun x i => .copy (2 * W (q x) + i))
      (fun {_shape _layer _wire} hx _ i => DirectoryGate.copy (((c 2).mul (w.comp hx)).add i))
  have frame : LayerDirectory (fun x => contourSidePanelFrame (q x) (P x) (R x)) :=
    A.parallelPair (B.parallelPair C)
  exact LayerDirectory.routeInto (s := fun x => contourSidePanelFrame (q x) (P x) (R x))
    (t := fun x => fractionTaylorPanelSchedule (q x) (depth x) (pDegree x) (rDegree x) (order x))
    (route := fun _ => AddressedGate.copy) frame (fractionTaylorPanelDirectory hq ht hp hr ho)
    (fun {_shape _layer _wire} _ _ i => .copy i)

end RelativizedClasses
