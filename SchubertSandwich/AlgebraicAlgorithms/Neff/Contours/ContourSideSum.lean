import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.BroadcastRecordReadout
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourSidePanels
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.SumPadding
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.SumFromRecords
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.PolynomialInverse

/-! # Denominator-cleared summation of the panels on one contour side -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q
private abbrev W (q : ℕ) := scaledPolynomialRecordWidth q
private abbrev H (q : ℕ) := 2 * W q + 2 * F q

/-- Unused slots in the power-of-two bank contain a zero fraction with denominator one. -/
def contourPanelGather (q count index wire : ℕ) : AddressedGate :=
  if index < count then .copy wire else .constant (decide (wire = 2 * 2 ^ q))

/-- Select or zero-pad one panel after its fixed-size calculation. -/
abbrev contourPanelArm (q depth pDegree rDegree order count : ℕ)
    (parameter : ℕ → LayerSchedule) (index : ℕ) : LayerSchedule :=
  (contourSidePanelSchedule q depth pDegree rDegree order (parameter index) (parameter (index
    + 1))).routeInto
    (bitSource (F q)) (contourPanelGather q count index)

/-- All panels receive the same polynomial and vertex packet. -/
abbrev contourPanelBank (q depth pDegree rDegree order count bankDepth : ℕ)
    (parameter : ℕ → LayerSchedule) : LayerSchedule :=
  broadcastFamily (contourPanelArm q depth pDegree rDegree order count parameter) (2 ^ bankDepth)

/-- Take one record from the start of each panel's output block. -/
def contourPanelSumRoute (q width wire : ℕ) : AddressedGate :=
  .copy (wire / F q * width + wire % F q)

/-- The common block width of the panel bank. -/
def contourPanelArmWidth (q depth pDegree rDegree order count : ℕ) (parameter : ℕ →
    LayerSchedule) : ℕ :=
  (contourPanelArm q depth pDegree rDegree order count parameter 0).width

/-- The oriented-side integral exactly sums the panel fraction records. -/
abbrev contourSideSumSchedule (q depth pDegree rDegree order count bankDepth : ℕ)
    (parameter : ℕ → LayerSchedule) : LayerSchedule :=
  (contourPanelBank q depth pDegree rDegree order count bankDepth parameter).routeInto
    (gaussianSumFromRecords q bankDepth) (contourPanelSumRoute q
      (contourPanelArmWidth q depth pDegree rDegree order count parameter))

private theorem contourPanelArm_eval {q depth pDegree rDegree order count bankDepth : ℕ}
    (hq : 2 ≤ q)
    (hd : depth ≤ q) (hc : order + 1 ≤ 2 ^ depth)
    (hp : pDegree < taylorBankHalf q) (hr : rDegree < taylorBankHalf q)
    (ho : order < taylorBankHalf q) (hproduct : order * rDegree < taylorBankHalf q)
    (p r : GaussianScaledPolynomial) (a b : GaussianFraction) (t : ℕ → GaussianFraction)
    (hp' : p.numerator.natDegree ≤ pDegree) (hr' : r.numerator.natDegree ≤ rDegree)
    (hn : ∀ j < count, r.value.eval (fractionContourPoint a b (t j)).value ≠ 0)
    (P : ℕ → LayerSchedule) (hL : ∀ j, (P j).literalCount = 0)
    (hR : ∀ j, (P j).resultCount = F q)
    (ht : ∀ j ≤ count, ∀ k : Fin (F q), (P j).circuit.eval
      (fun i => (Fin.elim0 (i.cast (hL j)) : Bool)) (k.cast (hR j).symm)
        = gaussianFractionRecordBits (t j) k)
    (j : Fin (2 ^ bankDepth)) (k : Fin (F q)) :
    let args := fun i : Fin count => fractionTaylorPanel p r (fractionContourPoint a b (t i.val))
      (fractionContourPoint a b (t (i.val + 1))) pDegree rDegree order
    (contourPanelArm q depth pDegree rDegree order count P j.val).circuit.eval (contourSideInputs
      p r a b) k =
      gaussianFractionRecordBits (GaussianFraction.padSumInputs args j) k := by
  intro args
  let T := contourSidePanelSchedule q depth pDegree rDegree order (P j.val) (P (j.val + 1))
  let input := contourSideInputs (q := q) p r a b
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (contourPanelGather q count j.val k.val).eval (T.contents input T.depth) = _
  by_cases h : j.val < count
  · rw [contourPanelGather, ite_eq_left h, AddressedGate.eval,
      GaussianFraction.padSumInputs, dite_eq_left h]
    have e := contourSidePanelSchedule_eval (P := P j.val) (R := P (j.val + 1)) hq hd hc hp hr ho
      hproduct p r a b (t j.val) (t (j.val + 1)) hp' hr' (hn _ h)
      (hL _) (hR _) (hL _) (hR _) (ht _ h.le) (ht _ (Nat.succ_le_of_lt h)) k
    rw [LayerSchedule.eval_eq_contents] at e
    exact e
  · rw [contourPanelGather, ite_eq_right h, AddressedGate.eval, GaussianFraction.padSumInputs,
    dite_eq_right h]
    exact (zeroFractionRecord_bit q k).symm

/-- The padding and bank routing preserve the exact finite panel sum. -/
theorem contourSideSumSchedule_eval {q depth pDegree rDegree order count bankDepth : ℕ} (hq : 2 ≤ q)
    (hd : depth ≤ q) (hc : order + 1 ≤ 2 ^ depth) (hb : bankDepth ≤ q) (hcount : count
      ≤ 2 ^ bankDepth)
    (hp : pDegree < taylorBankHalf q) (hr : rDegree < taylorBankHalf q)
    (ho : order < taylorBankHalf q) (hproduct : order * rDegree < taylorBankHalf q)
    (p r : GaussianScaledPolynomial) (a b : GaussianFraction) (t : ℕ → GaussianFraction)
    (hp' : p.numerator.natDegree ≤ pDegree) (hr' : r.numerator.natDegree ≤ rDegree)
    (hn : ∀ j < count, r.value.eval (fractionContourPoint a b (t j)).value ≠ 0)
    (P : ℕ → LayerSchedule) (hL : ∀ j, (P j).literalCount = 0)
    (hR : ∀ j, (P j).resultCount = F q)
    (ht : ∀ j ≤ count, ∀ k : Fin (F q), (P j).circuit.eval
      (fun i => (Fin.elim0 (i.cast (hL j)) : Bool)) (k.cast (hR j).symm)
        = gaussianFractionRecordBits (t j) k)
    (hW : ∀ j : Fin (2 ^ bankDepth),
      (contourPanelArm q depth pDegree rDegree order count P j.val).width =
        (contourPanelArm q depth pDegree rDegree order count P 0).width)
    (hD : ∀ j : Fin (2 ^ bankDepth),
      (contourPanelArm q depth pDegree rDegree order count P j.val).depth =
        (contourPanelArm q depth pDegree rDegree order count P 0).depth)
    (i : Fin (F q)) :
    (contourSideSumSchedule q depth pDegree rDegree order count bankDepth P).circuit.eval
      (contourSideInputs p r a b) i =
        gaussianFractionRecordBits (fractionContourPanelSum p r a b count pDegree rDegree
          order t) i := by
  let S := gaussianSumFromRecords q bankDepth
  let input := contourSideInputs (q := q) p r a b
  let term := fun j : Fin count => fractionTaylorPanel p r (fractionContourPoint a b (t j.val))
    (fractionContourPoint a b (t (j.val + 1))) pDegree rDegree order
  let bank : Fin (2 ^ bankDepth) → GaussianFraction := GaussianFraction.padSumInputs term
  have hlit : ∀ a, (contourPanelArm q depth pDegree rDegree order count P a).literalCount = H q :=
    fun _ => rfl
  have hres : ∀ a, (contourPanelArm q depth pDegree rDegree order count P a).resultCount = F q :=
    fun _ => rfl
  have hr := broadcastFamily_recordReadout (family := contourPanelArm q depth pDegree rDegree
    order count P)
    (blocks := 2 ^ bankDepth) (length := F q)
    (fun j => (hlit j.val).trans (hlit 0).symm) hW hD hres input
    (fun j => gaussianFractionRecordBits (bank j))
    (fun row bit => contourPanelArm_eval (bankDepth := bankDepth) hq hd hc hp hr ho hproduct
      p r a b t
      hp' hr' hn P hL hR ht row bit)
  have load : (fun j : Fin S.literalCount =>
      (contourPanelSumRoute q (contourPanelArmWidth q depth pDegree rDegree order count P)
        j.val).eval
      ((contourPanelBank q depth pDegree rDegree order count bankDepth P).contents input
        (contourPanelBank q depth pDegree rDegree order count bankDepth P).depth)) =
      gaussianFractionRecordsBits bank := by
    funext j
    rw [contourPanelSumRoute, AddressedGate.eval, contourPanelArmWidth]
    exact congrFun hr ⟨j.val, j.isLt⟩
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change S.contents _ S.depth i.val = _
  rw [load, ← S.eval_eq_contents, gaussianSumFromRecords_eval hb bank,
    GaussianFraction.sumBank_padSumInputs hcount]
  rfl

private theorem contourPanelArmDirectory {q depth pDegree rDegree order count : List Bool → ℕ}
    (hq : UnaryFn q) (hd : UnaryFn depth) (hp : DirectoryNat pDegree) (hr : DirectoryNat rDegree)
    (ho : DirectoryNat order) (hc : DirectoryNat count)
    {P : List Bool → ℕ → LayerSchedule} {index : List Bool → ℕ} (hi : DirectoryNat index)
    (hP : ∀ {shape : List Bool → List Bool} {k : List Bool → ℕ},
      shape ∈ FP → DirectoryNat k → LayerDirectory (fun x => P (shape x) (k x))) :
    LayerDirectory (fun x => contourPanelArm (q x) (depth x) (pDegree x) (rDegree x) (order x)
      (count x) (P x) (index x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  have Q : LayerDirectory (fun x => contourSidePanelSchedule (q x) (depth x) (pDegree x) (rDegree x)
      (order x) (P x (index x)) (P x (index x + 1))) :=
    contourSidePanelDirectory hq hd hp hr ho (hP id_mem_FP hi) (hP id_mem_FP (hi.add (c 1)))
  have S : LayerDirectory (fun x => bitSource (F (q x))) := LayerDirectory.source ((c 3).mul n)
  exact LayerDirectory.routeInto
    (s := fun x => contourSidePanelSchedule (q x) (depth x) (pDegree x) (rDegree x)
      (order x) (P x (index x)) (P x (index x + 1)))
    (t := fun x => bitSource (F (q x)))
    (route := fun x => contourPanelGather (q x) (count x) (index x)) Q S
    (fun {shape _layer wire} hs _ hw =>
      .branch ((hi.comp hs).lt (hc.comp hs)) (.copy hw) (.test (hw.eq ((c 2).mul (n.comp hs)))))

/-- The entire side sum has a compact descriptor from the descriptors of its parameters. -/
theorem contourSideSumDirectory {q depth pDegree rDegree order count bankDepth : List Bool → ℕ}
    (hq : UnaryFn q) (hd : UnaryFn depth) (hp : DirectoryNat pDegree) (hr : DirectoryNat rDegree)
    (ho : DirectoryNat order) (hc : DirectoryNat count) (hb : UnaryFn bankDepth)
    {P : List Bool → ℕ → LayerSchedule}
    (hP : ∀ {shape : List Bool → List Bool} {k : List Bool → ℕ},
      shape ∈ FP → DirectoryNat k → LayerDirectory (fun x => P (shape x) (k x))) :
    LayerDirectory (fun x => contourSideSumSchedule
      (q x) (depth x) (pDegree x) (rDegree x) (order x) (count x) (bankDepth x) (P x)) := by
  let c := DirectoryNat.constant
  let n := DirectoryNat.twoPow hq
  let f := (c 3).mul n
  have T : LayerDirectory (fun x => contourPanelArm (q x) (depth x) (pDegree x) (rDegree x)
    (order x)
      (count x) (P x) 0) := contourPanelArmDirectory hq hd hp hr ho hc (c 0) hP
  have bank : LayerDirectory (fun x =>
      contourPanelBank (q x) (depth x) (pDegree x) (rDegree x) (order x) (count x) (bankDepth x)
        (P x)) := by
    apply broadcastFamilyDirectory (DirectoryNat.twoPow hb) T
    intro shape block layer wire hs hi hl hw
    have Q : LayerDirectory (fun x => contourPanelArm (q (shape x)) (depth (shape x)) (pDegree
      (shape x))
        (rDegree (shape x)) (order (shape x)) (count (shape x)) (P (shape x)) (block x)) :=
      contourPanelArmDirectory (P := fun x => P (shape x)) (hq.comp hs) (hd.comp hs) (hp.comp hs)
        (hr.comp hs) (ho.comp hs) (hc.comp hs) hi (fun hf hk => hP (mem_FP_comp hf hs) hk)
    exact Q.router id_mem_FP hl hw
  apply bank.routeInto (gaussianSumFromRecordsDirectory hq hb)
  intro shape layer wire hs _ hw
  let w := f.comp hs
  exact .copy (((hw.div w).mul (T.width.comp hs)).add (hw.mod w))

end RelativizedClasses
