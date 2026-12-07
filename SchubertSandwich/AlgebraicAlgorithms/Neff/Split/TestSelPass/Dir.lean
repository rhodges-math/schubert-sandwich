import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.DirGates

/-! # Tests selection, pass block: the compact directory -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev cst := DirectoryNat.constant

/-- A bank of copies of `u` routed by a compact gate family. -/
theorem passBankRouter {u : List Bool → LayerSchedule} (hu : LayerDirectory u)
    {g : List Bool → ℕ → ℕ → AddressedGate}
    (hg : ∀ {shape : List Bool → List Bool} {b j : List Bool → ℕ}, shape ∈ FP → DirectoryNat b →
      DirectoryNat j → DirectoryGate (fun x => g (shape x) (b x) (j x))) :
    DirectoryRouter (fun x _ wire => bankRoute (u x) (g x) wire) := by
  intro shape layer wire hf _ hw
  unfold bankRoute
  exact .branch ((hw.mod (hu.width.comp hf)).lt (hu.literalCount.comp hf))
    (hg hf (hw.div (hu.width.comp hf)) (hw.mod (hu.width.comp hf))) (DirectoryGate.constant false)

/-- A single gate family on the wire. -/
theorem passWireRouter {g : List Bool → ℕ → AddressedGate}
    (hg : ∀ {shape : List Bool → List Bool} {j : List Bool → ℕ}, shape ∈ FP → DirectoryNat j →
      DirectoryGate (fun x => g (shape x) (j x))) :
    DirectoryRouter (fun x _ wire => g x wire) := by
  intro shape layer wire hf _ hw
  exact hg hf hw

/-- Compute a packed output address from the source schedule's width and the retained block size. -/
theorem passGather {u : List Bool → LayerSchedule} (hu : LayerDirectory u) {R : List Bool → ℕ}
    (hR : DirectoryNat R) {shape : List Bool → List Bool} {f : List Bool → ℕ} (hs : shape ∈ FP)
    (hf : DirectoryNat f) : DirectoryNat (fun x => bankGather (u (shape x)).width (R (shape x))
      (f x)) :=
  bankGatherDirectory hu.width hR hs hf

/-- The selection record width is computable from the unary word exponent. -/
theorem passSelW_dir {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryNat (fun x => neffSelectionWidth (q x)) :=
  (((cst 1).add ((cst 3).mul (passN_dir hq))).add ((cst 3).mul (passN_dir hq))).congr fun _ => rfl

section Block

variable {avoid variation : ℕ → ℕ → LayerSchedule} {q d r c : List Bool → ℕ}

/-- The binary directory can address the modular subtraction schedule. -/
theorem passSubDir (hq : UnaryFn q) : LayerDirectory (fun x => passSub (q x)) :=
  PolynomialSystems.Berkowitz.wordSubtractDirectory hq

/-- The binary directory addresses the stages through the contour radius computation. -/
theorem passS2Dir (hq : UnaryFn q) (hd : DirectoryNat d) (hr : DirectoryNat r)
    (hc : DirectoryNat c) : LayerDirectory (fun x => passS2 (q x) (d x) (r x) (c x)) := by
  have hS := passSubDir hq
  have h1 : LayerDirectory (fun x => passS1 (q x) (r x) (c x)) := by
    unfold passS1 passS0
    exact regStageDirectory (LayerDirectory.source ((passW_dir hq).add ((cst 2).mul
      (passN_dir hq))))
      (hS.replicate (cst 5)) (passB1_dir hq) (passB2_dir hq)
      (passBankRouter (g := fun x => passSub1Gate (q x) (r x) (c x)) hS fun hf hb hj =>
        passSub1Gate_dir (hq.comp hf) (hr.comp hf) (hc.comp hf) hb hj)
      (fun hs hf => passGather hS (passN_dir hq) hs hf)
  unfold passS2
  exact regStageDirectory h1
    (fractionGeometricRadiusDirectory hq hq (passDen_dir hd) (hc.add (cst 3)) (passSamples_dir
      hd hr hc))
    (passB2_dir hq) (passB3_dir hq) (fun _ _ _ => DirectoryGate.constant false) (fun _ hf => hf)

/-- A fixed number of vertex orientations gives an addressable schedule over the radius stage. -/
theorem passSVDir (hq : UnaryFn q) (hd : DirectoryNat d) (hr : DirectoryNat r)
    (hc : DirectoryNat c) (o : ℕ) : LayerDirectory (fun x => passSV (q x) (d x) (r x) (c x) o) := by
  induction o with
  | zero => exact passS2Dir hq hd hr hc
  | succ o ih =>
    show LayerDirectory (fun x => regStage (passSV (q x) (d x) (r x) (c x) o)
      (passB3 (q x) + o * (3 * (3 * 2 ^ q x))) ((passVert (q x) o).replicate 3)
      (bankRoute (passVert (q x) o) (passVertexGate (q x) (d x) (c x)))
      (passB3 (q x) + (o + 1) * (3 * (3 * 2 ^ q x)))
      (bankGather (passVert (q x) o).width (3 * 2 ^ q x)))
    have hV : LayerDirectory (fun x => passVert (q x) o) :=
      fractionSplitVertexDirectory hq (decide (2 ≤ o)) (decide (o % 2 = 1))
    have F := (cst 3).mul ((cst 3).mul (passN_dir hq))
    exact regStageDirectory ih (hV.replicate (cst 3)) ((passB3_dir hq).add ((cst o).mul F))
      ((passB3_dir hq).add ((cst (o + 1)).mul F))
      (passBankRouter (g := fun x => passVertexGate (q x) (d x) (c x)) hV fun hf hb hj =>
        passVertexGate_dir (hq.comp hf) (hd.comp hf) (hc.comp hf) hb hj)
      (fun hs hf => passGather hV ((cst 3).mul (passN_dir hq)) hs hf)

/-- Line-test directories and the parameter directories give a directory for the full pass block. -/
theorem passBlockDir (hq : UnaryFn q) (hd : DirectoryNat d) (hr : DirectoryNat r)
    (hc : DirectoryNat c) (hA : LayerDirectory (fun x => avoid (q x) (d x)))
    (hV : LayerDirectory (fun x => variation (q x) (d x))) :
    LayerDirectory (fun x => passBlock avoid variation (q x) (d x) (r x) (c x)) := by
  have hS := passSubDir hq
  have N := passN_dir hq
  have hB := balancedDisjunctionDirectory hq
  have h7 : LayerDirectory (fun x => passS7 avoid (q x) (d x) (r x) (c x)) := by
    unfold passS7
    exact regStageDirectory (passSVDir hq hd hr hc 4) (hA.replicate (cst 9)) (passB4_dir hq)
      (passB5_dir hq)
      (passBankRouter (g := fun x i j => passLineGate (q x) (c x) (passAvoidA i) (passAvoidB i) j)
        hA fun hf hb hj => passLineGate_dir (hq.comp hf) (hc.comp hf)
        (passAvoidA_dir hb) (passAvoidB_dir hb) hj)
      (fun hs hf => passGather hA (cst 1) hs hf)
  have h8 : LayerDirectory (fun x => passS8 avoid variation (q x) (d x) (r x) (c x)) := by
    unfold passS8
    exact regStageDirectory h7 (hV.replicate (cst 18)) (passB5_dir hq) (passB6_dir hq)
      (passBankRouter (g := fun x β j => passLineGate (q x) (c x) (passEdgeA β) (passEdgeB β) j) hV
        fun hf hb hj => passLineGate_dir (hq.comp hf) (hc.comp hf)
        (passEdgeA_dir hb) (passEdgeB_dir hb) hj)
      (fun hs hf => passGather hV ((cst 2).mul N) hs hf)
  have h9 : LayerDirectory (fun x => passS9 avoid variation (q x) (d x) (r x) (c x)) := by
    unfold passS9
    exact regStageDirectory h8 (hS.replicate (cst 18)) (passB6_dir hq) (passB7_dir hq)
      (passBankRouter (g := fun x => passL1Gate (q x)) hS fun hf hb hj => passL1Gate_dir
        (hq.comp hf) hb hj)
      (fun hs hf => passGather hS N hs hf)
  have h10 : LayerDirectory (fun x => passS10 avoid variation (q x) (d x) (r x) (c x)) := by
    unfold passS10
    exact regStageDirectory h9 (hS.replicate (cst 6)) (passB7_dir hq) (passB8_dir hq)
      (passBankRouter (g := fun x => passL2Gate (q x)) hS fun hf hb hj => passL2Gate_dir
        (hq.comp hf) hb hj)
      (fun hs hf => passGather hS N hs hf)
  have h11 : LayerDirectory (fun x => passS11 avoid variation (q x) (d x) (r x) (c x)) := by
    unfold passS11
    exact regStageDirectory h10 (hS.replicate (cst 6)) (passB8_dir hq) (passB9_dir hq)
      (passBankRouter (g := fun x => passTGate (q x)) hS fun hf hb hj => passTGate_dir
        (hq.comp hf) hb hj)
      (fun hs hf => passGather hS N hs hf)
  have h12 : LayerDirectory (fun x => passS12 avoid variation (q x) (d x) (r x) (c x)) := by
    unfold passS12
    exact regStageDirectory h11 hB (passB9_dir hq) (passB10_dir hq)
      (passWireRouter fun hf hj =>
        DirectoryGate.copy (((passW_dir (hq.comp hf)).add (passN_dir (hq.comp hf))).add hj))
      (fun _ _ => cst 0)
  have h13 : LayerDirectory (fun x => passS13 avoid variation (q x) (d x) (r x) (c x)) := by
    unfold passS13
    exact regStageDirectory h12 (LayerDirectory.source (cst 6)) (passB10_dir hq) (passB11_dir hq)
      (passWireRouter fun hf hj => DirectoryGate.neg
        (((passB8_dir (hq.comp hf)).add (hj.mul (passN_dir (hq.comp hf)))).add
          ((passN_dir (hq.comp hf)).sub (cst 1))))
      (fun _ hf => hf)
  have h14 : LayerDirectory (fun x => passS14 avoid variation (q x) (d x) (r x) (c x)) := by
    unfold passS14
    exact regStageDirectory h13 (LayerDirectory.source (cst 6)) (passB11_dir hq) (passB12_dir hq)
      (passWireRouter fun hf hj => passHGate_dir (hq.comp hf) hj) (fun _ hf => hf)
  have h15 : LayerDirectory (fun x => passS15 avoid variation (q x) (d x) (r x) (c x)) := by
    unfold passS15
    exact regStageDirectory h14 (LayerDirectory.source ((cst 6).mul N)) (passB12_dir hq)
      (passB13_dir hq) (passWireRouter fun hf hj => passCountGate_dir (hq.comp hf) hj)
      (fun _ hf => hf)
  have h16 : LayerDirectory (fun x => passS16 avoid variation (q x) (d x) (r x) (c x)) := by
    unfold passS16
    exact regStageDirectory h15 (hS.replicate (cst 4)) (passB13_dir hq) (passB14_dir hq)
      (passBankRouter (g := fun x => passCmpGate (q x) (d x)) hS fun hf hb hj => passCmpGate_dir
        (hq.comp hf) (hd.comp hf) hb hj)
      (fun hs hf => passGather hS N hs hf)
  have h17 : LayerDirectory (fun x => passS17 avoid variation (q x) (d x) (r x) (c x)) := by
    unfold passS17
    exact regStageDirectory h16 (hB.replicate (cst 2)) (passB14_dir hq) (passB15_dir hq)
      (passBankRouter (g := fun x s j => .copy (passB13 (q x) + s * 2 ^ q x + j)) hB fun hf hb hj =>
        DirectoryGate.copy
        (((passB13_dir (hq.comp hf)).add (hb.mul (passN_dir (hq.comp hf)))).add hj))
      (fun hs hf => passGather hB (cst 1) hs hf)
  have h18 : LayerDirectory (fun x => passS18 avoid variation (q x) (d x) (r x) (c x)) := by
    unfold passS18
    exact regStageDirectory h17 (LayerDirectory.source (cst 16)) (passB15_dir hq) (passB16_dir hq)
      (passWireRouter fun hf hj => passYGate_dir (hq.comp hf) hj) (fun _ hf => hf)
  have h19 : LayerDirectory (fun x => passS19 avoid variation (q x) (d x) (r x) (c x)) := by
    unfold passS19
    exact regStageDirectory h18 (balancedDisjunctionDirectory (UnaryFn.const 4)) (passB16_dir hq)
      ((passB16_dir hq).add (cst 1))
      (passWireRouter fun hf hj => DirectoryGate.copy ((passB15_dir (hq.comp hf)).add hj))
      (fun _ _ => cst 0)
  unfold passBlock
  exact h19.routeInto (LayerDirectory.source (passSelW_dir hq))
    (passWireRouter (g := fun x => passOutGate (q x) (c x)) fun hf hj => passOutGate_dir
      (hq.comp hf) (hc.comp hf) hj)

end Block

end RelativizedClasses
