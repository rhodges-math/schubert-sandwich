import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourSideSum
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.RayParameterSchedule
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.Dims

/-! # The geometric ray and the uniformly partitioned vertical side -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q

open LayerSchedule in
/-- The ray parameter schedules share their dimensions. -/
theorem fractionRayParameterSchedule_dims (q depth denominator precision samples j j' : ℕ) :
    (fractionRayParameterSchedule q depth denominator precision samples j).dims =
      (fractionRayParameterSchedule q depth denominator precision samples j').dims :=
  dims_routeInto
    (dims_routeInto
      (dims_parallelPair
        (dims_routeInto
          (dims_parallelPair rfl (dims_routeInto rfl (dims_routeInto rfl rfl)))
          rfl)
        rfl)
      rfl)
    rfl

open LayerSchedule in
private theorem contourSidePointArm_dims (q : ℕ) {X Y : LayerSchedule} (h : X.dims = Y.dims) :
    (contourSidePointArm q X).dims = (contourSidePointArm q Y).dims :=
  dims_routeInto rfl (dims_routeInto (dims_parallelPair rfl (dims_routeInto rfl h)) rfl)

open LayerSchedule in
/-- Panel arms share their dimensions when the parameter schedules do. -/
theorem contourPanelArm_dims (q depth pDegree rDegree order count : ℕ) {P : ℕ → LayerSchedule}
    (hP : ∀ j j', (P j).dims = (P j').dims) (j j' : ℕ) :
    (contourPanelArm q depth pDegree rDegree order count P j).dims =
      (contourPanelArm q depth pDegree rDegree order count P j').dims :=
  dims_routeInto
    (dims_routeInto
      (dims_parallelPair rfl
        (dims_parallelPair (contourSidePointArm_dims q (hP j j'))
          (contourSidePointArm_dims q (hP (j + 1) (j' + 1)))))
      rfl)
    rfl

/-- Width form of `contourPanelArm_dims` for the panel bank. -/
theorem contourPanelArm_width_eq (q depth pDegree rDegree order count bankDepth : ℕ) {P : ℕ
    → LayerSchedule}
    (hP : ∀ j j', (P j).dims = (P j').dims) (j : Fin (2 ^ bankDepth)) :
    (contourPanelArm q depth pDegree rDegree order count P j.val).width =
      (contourPanelArm q depth pDegree rDegree order count P 0).width :=
  @LayerSchedule.width_eq_of_dims (contourPanelArm q depth pDegree rDegree order count P j.val)
    (contourPanelArm q depth pDegree rDegree order count P 0)
    (contourPanelArm_dims q depth pDegree rDegree order count hP j.val 0)

/-- Depth form of `contourPanelArm_dims` for the panel bank. -/
theorem contourPanelArm_depth_eq (q depth pDegree rDegree order count bankDepth : ℕ) {P : ℕ
    → LayerSchedule}
    (hP : ∀ j j', (P j).dims = (P j').dims) (j : Fin (2 ^ bankDepth)) :
    (contourPanelArm q depth pDegree rDegree order count P j.val).depth =
      (contourPanelArm q depth pDegree rDegree order count P 0).depth :=
  @LayerSchedule.depth_eq_of_dims (contourPanelArm q depth pDegree rDegree order count P j.val)
    (contourPanelArm q depth pDegree rDegree order count P 0)
    (contourPanelArm_dims q depth pDegree rDegree order count hP j.val 0)

/-- Count the initial interval from the center and the successive geometric intervals. -/
noncomputable abbrev contourRaySumSchedule (q depth pDegree rDegree order bankDepth denominator
    precision samples : ℕ) :
    LayerSchedule :=
  contourSideSumSchedule q depth pDegree rDegree order (samples + 1) bankDepth
    (fractionRayParameterSchedule q bankDepth denominator precision samples)

/-- The vertical side uses exactly sixteen equal steps. -/
noncomputable abbrev contourVerticalSumSchedule (q depth pDegree rDegree order : ℕ)
    : LayerSchedule :=
  contourSideSumSchedule q depth pDegree rDegree order 16 4 (fun i => realFractionConstantSchedule
    q i 16)

/-- The geometric grid schedule computes the corresponding exact side sum. -/
theorem contourRaySumSchedule_eval {q depth pDegree rDegree order bankDepth denominator precision
    samples : ℕ}
    (hq : 2 ≤ q) (hd : depth ≤ q) (hc : order + 1 ≤ 2 ^ depth)
    (hb : bankDepth ≤ q) (hn : samples + 1 ≤ 2 ^ bankDepth)
    (hp : pDegree < taylorBankHalf q) (hr : rDegree < taylorBankHalf q)
    (ho : order < taylorBankHalf q) (hproduct : order * rDegree < taylorBankHalf q)
    (hden : 0 < denominator) (p r : GaussianScaledPolynomial) (a b : GaussianFraction)
    (hp' : p.numerator.natDegree ≤ pDegree) (hr' : r.numerator.natDegree ≤ rDegree)
    (hroot : ∀ j < samples + 1, r.value.eval
      (fractionContourPoint a b (fractionRayParameter denominator hden precision samples
        j)).value ≠ 0)
    (i : Fin (F q)) :
    (contourRaySumSchedule q depth pDegree rDegree order bankDepth denominator precision
      samples).circuit.eval
      (contourSideInputs p r a b) i =
        gaussianFractionRecordBits (fractionContourPanelSum p r a b (samples + 1) pDegree
          rDegree order
          (fractionRayParameter denominator hden precision samples)) i := by
  have hb' : 3 ≤ 2 ^ q := (by decide : 3 ≤ 2 ^ (2 : ℕ)).trans (Nat.pow_le_pow_right (by decide) hq)
  have main := contourSideSumSchedule_eval hq hd hc hb hn hp hr ho hproduct p r a b
    (fractionRayParameter denominator hden precision samples) hp' hr' hroot
    (fractionRayParameterSchedule q bankDepth denominator precision samples) (fun _ => rfl)
      (fun _ => rfl)
    (fun j hj k => fractionRayParameterSchedule_eval hb' (by omega) hj hden _ k)
    (contourPanelArm_width_eq q depth pDegree rDegree order (samples + 1) bankDepth
      (P := fractionRayParameterSchedule q bankDepth denominator precision samples)
      (fractionRayParameterSchedule_dims q bankDepth denominator precision samples))
    (contourPanelArm_depth_eq q depth pDegree rDegree order (samples + 1) bankDepth
      (P := fractionRayParameterSchedule q bankDepth denominator precision samples)
      (fractionRayParameterSchedule_dims q bankDepth denominator precision samples)) i
  rw [LayerSchedule.eval_eq_contents] at main ⊢
  exact main

/-- The constant grid schedule computes the corresponding exact vertical-side sum. -/
theorem contourVerticalSumSchedule_eval {q depth pDegree rDegree order : ℕ}
    (hq : 4 ≤ q) (hd : depth ≤ q) (hc : order + 1 ≤ 2 ^ depth)
    (hp : pDegree < taylorBankHalf q) (hr : rDegree < taylorBankHalf q)
    (ho : order < taylorBankHalf q) (hproduct : order * rDegree < taylorBankHalf q)
    (p r : GaussianScaledPolynomial) (a b : GaussianFraction)
    (hp' : p.numerator.natDegree ≤ pDegree) (hr' : r.numerator.natDegree ≤ rDegree)
    (hroot : ∀ j : ℕ, j < 16 → r.value.eval
      (fractionContourPoint a b (GaussianFraction.realQuotient j 16 (by decide))).value ≠ 0)
    (i : Fin (F q)) :
    (contourVerticalSumSchedule q depth pDegree rDegree order).circuit.eval (contourSideInputs
      p r a b) i =
      gaussianFractionRecordBits (fractionContourPanelSum p r a b 16 pDegree rDegree order
        (fun j => GaussianFraction.realQuotient j 16 (by decide))) i := by
  have hL : ∀ j, (realFractionConstantSchedule q j 16).literalCount = 0 := fun _ => rfl
  have hR : ∀ j, (realFractionConstantSchedule q j 16).resultCount = F q := fun _ => rfl
  have hP : ∀ j j', (realFractionConstantSchedule q j 16).dims = (realFractionConstantSchedule q j'
    16).dims := fun _ _ => LayerSchedule.dims_routeInto rfl rfl
  have hW := contourPanelArm_width_eq q depth pDegree rDegree order 16 4 (P := fun j =>
    realFractionConstantSchedule q j 16) hP
  have hD := contourPanelArm_depth_eq q depth pDegree rDegree order 16 4 (P := fun j =>
    realFractionConstantSchedule q j 16) hP
  have ht : ∀ j ≤ 16, ∀ k : Fin (F q), (realFractionConstantSchedule q j 16).circuit.eval
      (fun i => (Fin.elim0 (i.cast (hL j)) : Bool)) (k.cast (hR j).symm) =
        gaussianFractionRecordBits (GaussianFraction.realQuotient j 16 (by decide)) k :=
    fun j _ k => realFractionConstantSchedule_eval (numerator := j) (by decide : 0 < 16) _ k
  have main := contourSideSumSchedule_eval (by omega) hd hc hq (by decide) hp hr ho hproduct p r a b
    (fun j => GaussianFraction.realQuotient j 16 (by decide)) hp' hr' hroot (fun j =>
      realFractionConstantSchedule q j 16) hL hR ht hW hD i
  rw [LayerSchedule.eval_eq_contents] at main ⊢
  exact main

/-- Geometric radius and index selection both use the checked compact arithmetic. -/
theorem contourRaySumDirectory {q depth pDegree rDegree order bankDepth denominator precision
    samples : List Bool → ℕ}
    (hq : UnaryFn q) (hd : UnaryFn depth) (hp : DirectoryNat pDegree) (hr : DirectoryNat rDegree)
    (ho : DirectoryNat order) (hb : UnaryFn bankDepth) (hden : DirectoryNat denominator)
    (hprec : DirectoryNat precision) (hn : DirectoryNat samples) :
    LayerDirectory (fun x => contourRaySumSchedule (q x) (depth x) (pDegree x) (rDegree x) (order x)
      (bankDepth x) (denominator x) (precision x) (samples x)) := by
  apply contourSideSumDirectory hq hd hp hr ho (hn.add (DirectoryNat.constant 1)) hb
  intro shape index hs hi
  exact fractionRayParameterDirectory (hq.comp hs) (hb.comp hs) (hden.comp hs) (hprec.comp hs)
    (hn.comp hs) hi

/-- The uniform vertical grid needs only the index and the constant denominator. -/
theorem contourVerticalSumDirectory {q depth pDegree rDegree order : List Bool → ℕ}
    (hq : UnaryFn q) (hd : UnaryFn depth) (hp : DirectoryNat pDegree) (hr : DirectoryNat rDegree)
    (ho : DirectoryNat order) :
    LayerDirectory (fun x => contourVerticalSumSchedule (q x) (depth x) (pDegree x) (rDegree x)
      (order x)) := by
  apply contourSideSumDirectory hq hd hp hr ho (DirectoryNat.constant 16) (UnaryFn.const 4)
  intro shape index hs hi
  exact realFractionConstantDirectory (hq.comp hs) hi (DirectoryNat.constant 16)

end RelativizedClasses
