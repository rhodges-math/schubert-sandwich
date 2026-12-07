import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelAsm.List
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction2.TestStageKit
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests

/-! # Tests selection, assembly: the selection schedule

1. `selStage1`: the candidate bank beside the node record.
2. `selStage2`: one option arm per option slot `o = s * 2 ^ q + β`: the pass block on
   (record, candidate word of slot `s`, band `β`), followed by the negated flag
   `¬ (pass ∧ valid s ∧ β < 2 d + 1)` (a disjunction of negations).
3. `firstSlotSelect` over the option flags and the pass blocks' record bits.
-/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Inputs of the flag disjunction: the negated pass bit and the negated extra literals. -/
def optFlagRoute (pw lp i : ℕ) : AddressedGate :=
  if i = 0 then .neg 0 else if i = 1 then .neg (pw + lp)
  else if i = 2 then .neg (pw + lp + 1) else .constant false

/-- The pass block with two extra literals (valid, band in range); wire `0` is the negated flag. -/
abbrev optArm (P : LayerSchedule) : LayerSchedule :=
  ((bitSource (P.literalCount + 2)).extendWith P AddressedGate.copy).extendWith
    (balancedDisjunction 2) (optFlagRoute P.width P.literalCount)

/-- Literal `i` of option arm `o`, read from stage one (`cw` = candidate bank width). -/
def optGate (q d cw o i : ℕ) : AddressedGate :=
  if i < scaledPolynomialRecordWidth q then .copy (cw + i)
  else if i < scaledPolynomialRecordWidth q + 2 ^ q then
    .copy (o / 2 ^ q * (1 + 2 ^ q) + 1 + (i - scaledPolynomialRecordWidth q))
  else if i < scaledPolynomialRecordWidth q + 2 * 2 ^ q then
    .constant ((o % 2 ^ q).testBit (i - scaledPolynomialRecordWidth q - 2 ^ q))
  else if i = scaledPolynomialRecordWidth q + 2 * 2 ^ q then .copy (o / 2 ^ q * (1 + 2 ^ q))
  else .constant (decide (o % 2 ^ q < 2 * d + 1))

/-- Option slots: `2 ^ selOptBits q`. -/
abbrev selOptBits (q : ℕ) : ℕ := candSlotBits q + q

/-- Record bits per option: center record, band, two cone degree words. -/
abbrev selRecordWidth (q : ℕ) : ℕ := 6 * 2 ^ q

/-- Flags (negated arm wire `0`), then the record bits `1 ..` of each pass block. -/
def selFinalRoute (q aw k : ℕ) : AddressedGate :=
  if k < 2 ^ selOptBits q then .neg (k * aw)
  else .copy ((k - 2 ^ selOptBits q) / selRecordWidth q * aw + 4 +
    (1 + (k - 2 ^ selOptBits q) % selRecordWidth q))

section

variable (cand pass : ℕ → ℕ → ℕ → ℕ → LayerSchedule)

/-- Run the candidate circuit and retain the input polynomial record beside its output. -/
abbrev selStage1 (q d r c : ℕ) : LayerSchedule :=
  (bitSource (scaledPolynomialRecordWidth q)).extendWith (cand q d r c) AddressedGate.copy

/-- Run each candidate-band option in parallel on its routed input. -/
abbrev selStage2 (q d r c : ℕ) : LayerSchedule :=
  (selStage1 cand q d r c).extendWith ((optArm (pass q d r c)).replicate (2 ^ selOptBits q))
    (blockRoute (optArm (pass q d r c)).width (optArm (pass q d r c)).literalCount
      (optGate q d (cand q d r c).width))

/-- The selection schedule. -/
abbrev selSchedule (q d r c : ℕ) : LayerSchedule :=
  (selStage2 cand pass q d r c).routeInto (firstSlotSelect (selOptBits q) (selRecordWidth q))
    (selFinalRoute q (optArm (pass q d r c)).width)

end

/-! ## Uniformity -/

section

variable {cand pass : ℕ → ℕ → ℕ → ℕ → LayerSchedule}
  {q d r c : List Bool → ℕ}

private theorem selRecordWidth_dir (hq : UnaryFn q) :
    DirectoryNat (fun x => scaledPolynomialRecordWidth (q x)) :=
  let N := DirectoryNat.twoPow hq
  ((DirectoryNat.constant 2).mul (N.mul N)).add N

/-- The option arm has a uniform connection directory when its pass schedule does. -/
theorem optArm_directory {P : List Bool → LayerSchedule} (hP : LayerDirectory P) :
    LayerDirectory (fun x => optArm (P x)) := by
  have A : LayerDirectory (fun x => (bitSource ((P x).literalCount + 2)).extendWith (P x)
      AddressedGate.copy) := by
    refine (LayerDirectory.source (hP.literalCount.add (DirectoryNat.constant 2))).extendWith hP ?_
    intro shape layer wire _ _ hw
    exact .copy hw
  refine A.extendWith (balancedDisjunctionDirectory (UnaryFn.const 2)) ?_
  intro shape layer wire hs _ hw
  let pw := hP.width.comp hs
  let lp := hP.literalCount.comp hs
  refine .branch (hw.eq (DirectoryNat.constant 0)) (.neg (DirectoryNat.constant 0)) ?_
  refine .branch (hw.eq (DirectoryNat.constant 1)) (.neg (pw.add lp)) ?_
  refine .branch (hw.eq (DirectoryNat.constant 2)) (.neg ((pw.add lp).add (DirectoryNat.constant
    1))) ?_
  exact DirectoryGate.constant false

/-- The option's input gate is addressable from the shape, candidate-band address and wire index. -/
theorem optGate_directory (hq : UnaryFn q) (hd : DirectoryNat d) {cw : List Bool → ℕ}
    (hcw : DirectoryNat cw) {shape : List Bool → List Bool} {o i : List Bool → ℕ} (hs : shape ∈ FP)
    (ho : DirectoryNat o) (hi : DirectoryNat i) :
    DirectoryGate (fun x => optGate (q (shape x)) (d (shape x)) (cw (shape x)) (o x) (i x)) := by
  let W := (selRecordWidth_dir hq).comp hs
  let N := (DirectoryNat.twoPow hq).comp hs
  let D := hd.comp hs
  let C := hcw.comp hs
  let one := DirectoryNat.constant 1
  let two := DirectoryNat.constant 2
  refine .branch (hi.lt W) (.copy (C.add hi)) ?_
  refine .branch (hi.lt (W.add N)) (.copy ((((ho.div N).mul (one.add N)).add one).add
    (hi.sub W))) ?_
  refine .branch (hi.lt (W.add (two.mul N))) (.literal ((ho.mod N).testBit ((hi.sub W).sub N))) ?_
  refine .branch (hi.eq (W.add (two.mul N))) (.copy ((ho.div N).mul (one.add N))) ?_
  exact DirectoryGate.test ((ho.mod N).lt ((two.mul D).add one))

/-- Uniform candidate and pass circuits give a uniform directory for first passing split
selection. -/
theorem selSchedule_directory (hcand : ∀ {q d r c : List Bool → ℕ}, UnaryFn q → DirectoryNat d →
      DirectoryNat r → DirectoryNat c → LayerDirectory (fun x => cand (q x) (d x) (r x) (c x)))
    (hpass : ∀ {q d r c : List Bool → ℕ}, UnaryFn q → DirectoryNat d → DirectoryNat r →
      DirectoryNat c → LayerDirectory (fun x => pass (q x) (d x) (r x) (c x)))
    (hq : UnaryFn q) (hd : DirectoryNat d) (hr : DirectoryNat r) (hc : DirectoryNat c) :
    LayerDirectory (fun x => selSchedule cand pass (q x) (d x) (r x) (c x)) := by
  have C := hcand hq hd hr hc
  have A := optArm_directory (hpass hq hd hr hc)
  have ht : UnaryFn (fun x => selOptBits (q x)) :=
    (((UnaryFn.const 2).mul hq).add (UnaryFn.const 5)).add hq
  have S1 : LayerDirectory (fun x => selStage1 cand (q x) (d x) (r x) (c x)) := by
    refine (LayerDirectory.source (selRecordWidth_dir hq)).extendWith C ?_
    intro shape layer wire _ _ hw
    exact .copy hw
  have S2 : LayerDirectory (fun x => selStage2 cand pass (q x) (d x) (r x) (c x)) := by
    refine S1.extendWith (A.replicate (DirectoryNat.twoPow ht)) ?_
    exact blockRoute_directory
      (g := fun shape => optGate (q shape) (d shape) (cand (q shape) (d shape) (r shape)
        (c shape)).width)
      A.width A.literalCount
      (fun hs hb hi => optGate_directory hq hd C.width hs hb hi)
  refine S2.routeInto (firstSlotSelectDirectory ht ((DirectoryNat.constant 6).mul
    (DirectoryNat.twoPow hq))) ?_
  intro shape layer wire hs _ hw
  let T := (DirectoryNat.twoPow ht).comp hs
  let R := ((DirectoryNat.constant 6).mul (DirectoryNat.twoPow hq)).comp hs
  let aw := A.width.comp hs
  let k := hw.sub T
  refine .branch (hw.lt T) (.neg (hw.mul aw)) ?_
  exact .copy (((((k.div R).mul aw).add (DirectoryNat.constant 4)).add
    ((DirectoryNat.constant 1).add (k.mod R))))

/-- The option arm preserves unary computability of the pass schedule depth. -/
theorem optArm_depth_unary {P : List Bool → LayerSchedule} (hP : UnaryFn (fun x => (P x).depth)) :
    UnaryFn (fun x => (optArm (P x)).depth) :=
  extendWithDepth_unary (extendWithDepth_unary ((UnaryFn.const 0).of_eq (fun _ => rfl)) hP _)
    ((UnaryFn.const 2).of_eq (fun _ => rfl)) _

/-- The final selection depth is computable in unary from the two stages and word exponent. -/
theorem selSchedule_depth_unary
    (hcand : UnaryFn (fun x => (cand (q x) (d x) (r x) (c x)).depth))
    (hpass : UnaryFn (fun x => (pass (q x) (d x) (r x) (c x)).depth)) (hq : UnaryFn q) :
    UnaryFn (fun x => (selSchedule cand pass (q x) (d x) (r x) (c x)).depth) := by
  have ht : UnaryFn (fun x => selOptBits (q x)) :=
    (((UnaryFn.const 2).mul hq).add (UnaryFn.const 5)).add hq
  have S1 := extendWithDepth_unary (s := fun x => bitSource (scaledPolynomialRecordWidth (q x)))
    ((UnaryFn.const 0).of_eq (fun _ => rfl)) hcand (fun _ => AddressedGate.copy)
  have Rep : UnaryFn (fun x => ((optArm (pass (q x) (d x) (r x) (c x))).replicate
      (2 ^ selOptBits (q x))).depth) :=
    (optArm_depth_unary hpass).of_eq (fun _ => rfl)
  have S2 := extendWithDepth_unary S1 Rep
    (fun x => blockRoute (optArm (pass (q x) (d x) (r x) (c x))).width
      (optArm (pass (q x) (d x) (r x) (c x))).literalCount
      (optGate (q x) (d x) (cand (q x) (d x) (r x) (c x)).width))
  have F : UnaryFn (fun x => (firstSlotSelect (selOptBits (q x)) (selRecordWidth
    (q x))).depth) := by
    refine ((((ht.add (UnaryFn.const 3)).add (UnaryFn.const 1)).add (ht.add (UnaryFn.const 2))).add
      (UnaryFn.const 1)).of_eq (fun x => ?_)
    rw [firstSlotSelect_depth]
    change _ = 0 + (1 + selOptBits (q x)) + 2 + 1 + ((0 + (1 + selOptBits (q x))) + (1 + 0)) + 1
    omega
  exact routeIntoDepth_unary S2 F _

end

end RelativizedClasses
