import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Defs
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.DispatchDegreeDirectory
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.DispatchSelectDirectory

/-! # Directories and unary depth of the node schedules

The uniformity clauses of `NeffSelectionTests` and `NeffFactorStep` are taken as hypotheses
`SelectUniform select` and `FactorUniform factor`. -/

namespace RelativizedClasses

open Complexity

/-- The uniformity clauses of the Tests layer. -/
def SelectUniform (select : ℕ → ℕ → ℕ → ℕ → LayerSchedule) : Prop :=
  (∀ {q d r c : List Bool → ℕ}, UnaryFn q → DirectoryNat d → DirectoryNat r → DirectoryNat c →
      LayerDirectory (fun x => select (q x) (d x) (r x) (c x))) ∧
    (∀ {q d r c : List Bool → ℕ}, UnaryFn q → DirectoryNat d → DirectoryNat r → DirectoryNat c →
      UnaryFn (fun x => (select (q x) (d x) (r x) (c x)).depth))

/-- The uniformity clauses of the Factors layer. -/
def FactorUniform (factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule) : Prop :=
  (∀ {q d k r c m : List Bool → ℕ} (side : Bool), UnaryFn q → DirectoryNat d → DirectoryNat k →
      DirectoryNat r → DirectoryNat c → DirectoryNat m →
      LayerDirectory (fun x => factor (q x) (d x) (k x) (r x) (c x) (m x) side)) ∧
    (∀ {q d k r c m : List Bool → ℕ} (side : Bool), UnaryFn q → DirectoryNat d → DirectoryNat k →
      DirectoryNat r → DirectoryNat c → DirectoryNat m →
      UnaryFn (fun x => (factor (q x) (d x) (k x) (r x) (c x) (m x) side).depth))

/-- The split selection record's width has a binary directory. -/
theorem selectionWidth_directory {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryNat (fun x => neffSelectionWidth (q x)) :=
  let N := DirectoryNat.twoPow hq
  ((DirectoryNat.constant 1).add ((DirectoryNat.constant 3).mul N)).add
    ((DirectoryNat.constant 3).mul N)

/-- Each side's cone-degree field has a binary offset directory. -/
theorem coneOffset_directory {q : List Bool → ℕ} (hq : UnaryFn q) (side : Bool) :
    DirectoryNat (fun x => coneOffset (q x) side) :=
  let N := DirectoryNat.twoPow hq
  ((DirectoryNat.constant 1).add ((DirectoryNat.constant 3).mul N)).add
    ((DirectoryNat.constant (side.toNat + 1)).mul N)

section

variable {select : ℕ → ℕ → ℕ → ℕ → LayerSchedule}
  {factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule}
  {q d r c m Wf Df : List Bool → ℕ}

/-- Dispatching to the chosen cone degree gives a uniform factor schedule on each side. -/
theorem factorSide_directory (hF : FactorUniform factor) (side : Bool) (hq : UnaryFn q)
    (hd : DirectoryNat d) (hr : DirectoryNat r) (hc : DirectoryNat c) (hm : DirectoryNat m)
    (hWf : DirectoryNat Wf) (hDf : DirectoryNat Df) :
    LayerDirectory (fun x => factorSide factor (q x) (d x) (r x) (c x) (m x) side (Wf x) (Df x)) :=
  wordDispatch_directory (branch := fun x k => factor (q x) (d x) k (r x) (c x) (m x) side)
    (fun {_ _} hf hb => hF.1 side (hq.comp hf) (hd.comp hf) hb (hr.comp hf) (hc.comp hf)
      (hm.comp hf))
    hq ((recordWidth_directory hq).add (selectionWidth_directory hq))
    ((recordWidth_directory hq).add (coneOffset_directory hq side)) hWf hDf
      (recordWidth_directory hq)

/-- The padded one-side factor schedule has unary-computable depth. -/
theorem factorSide_depth_unary (side : Bool) (hq : UnaryFn q) (hDf : UnaryFn Df)
    (hD : ∀ x k, k < 2 ^ q x → (factor (q x) (d x) k (r x) (c x) (m x) side).depth ≤ Df x) :
    UnaryFn (fun x => (factorSide factor (q x) (d x) (r x) (c x) (m x) side (Wf x) (Df x)).depth) :=
  wordDispatch_depth_unary (branch := fun x k => factor (q x) (d x) k (r x) (c x) (m x) side)
    hq hDf hD

/-- Selecting a split and computing both factors gives a uniform directory. -/
theorem splitArm_directory (hS : SelectUniform select) (hF : FactorUniform factor) (hq : UnaryFn q)
    (hd : DirectoryNat d) (hr : DirectoryNat r) (hc : DirectoryNat c) (hm : DirectoryNat m)
    (hWf : DirectoryNat Wf) (hDf : DirectoryNat Df) :
    LayerDirectory (fun x => splitArm select factor (q x) (d x) (r x) (c x) (m x) (Wf x)
      (Df x)) := by
  refine (appendSchedule_directory (hS.1 hq hd hr hc) (recordWidth_directory hq)).routeInto
    (foundSelect_directory (factorSide_directory hF false hq hd hr hc hm hWf hDf)
      (factorSide_directory hF true hq hd hr hc hm hWf hDf)
      (LayerDirectory.source ((recordWidth_directory hq).add (selectionWidth_directory hq))) hq
      (recordWidth_directory hq)) ?_
  intro shape layer wire hf _ hw
  exact DirectoryGate.copy hw

/-- The split arm has unary-computable depth from its selection stage and padded factor budget. -/
theorem splitArm_depth_unary (hS : SelectUniform select) (hq : UnaryFn q)
    (hd : DirectoryNat d) (hr : DirectoryNat r) (hc : DirectoryNat c) (hDf : UnaryFn Df)
    (hD : ∀ x k side, k < 2 ^ q x → (factor (q x) (d x) k (r x) (c x) (m x) side).depth ≤ Df x) :
    UnaryFn (fun x => (splitArm select factor (q x) (d x) (r x) (c x) (m x) (Wf x) (Df x)).depth) :=
  routeIntoDepth_unary (appendSchedule_depth_unary (hS.2 hq hd hr hc))
    (foundSelect_depth_unary (factorSide_depth_unary false hq hDf (fun x k hk => hD x k false hk))
      (factorSide_depth_unary true hq hDf (fun x k hk => hD x k true hk))
      ((UnaryFn.const 0).of_eq (fun _ => rfl))) _

/-- The constant-input branch and split branch give a uniform node arm. -/
theorem nodeArm_directory (hS : SelectUniform select) (hF : FactorUniform factor) (hq : UnaryFn q)
    (hd : DirectoryNat d) (hr : DirectoryNat r) (hc : DirectoryNat c) (hm : DirectoryNat m)
    (hWf : DirectoryNat Wf) (hDf : DirectoryNat Df) :
    LayerDirectory (fun x => nodeArm select factor (q x) (d x) (r x) (c x) (m x) (Wf x)
      (Df x)) := by
  refine ((smallBranch_directory hq).parallelPair
    (splitArm_directory hS hF hq hd hr hc hm hWf hDf)).routeInto
      (wordMuxDirectory ((DirectoryNat.constant 2).mul (recordWidth_directory hq))) ?_
  intro shape layer wire hf _ hw
  exact DirectoryGate.branch (hw.eq (DirectoryNat.constant 0))
    (DirectoryGate.test ((hd.comp hf).le (DirectoryNat.constant 1)))
    (DirectoryGate.copy (hw.sub (DirectoryNat.constant 1)))

/-- The node arm has unary-computable depth with the common factor-depth budget. -/
theorem nodeArm_depth_unary (hS : SelectUniform select) (hq : UnaryFn q)
    (hd : DirectoryNat d) (hr : DirectoryNat r) (hc : DirectoryNat c) (hDf : UnaryFn Df)
    (hD : ∀ x k side, k < 2 ^ q x → (factor (q x) (d x) k (r x) (c x) (m x) side).depth ≤ Df x) :
    UnaryFn (fun x => (nodeArm select factor (q x) (d x) (r x) (c x) (m x) (Wf x) (Df x)).depth) :=
  routeIntoDepth_unary (parallelPairDepth_unary smallBranch_depth_unary
    (splitArm_depth_unary hS hq hd hr hc hDf hD)) ((UnaryFn.const 3).of_eq (fun _ => rfl)) _

end

section

variable {select : ℕ → ℕ → ℕ → ℕ → LayerSchedule}
  {factor : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → LayerSchedule}
  {q r c m Wb Db : List Bool → ℕ} {Wf Df : List Bool → ℕ → ℕ}

/-- Dispatching on the encoded polynomial degree gives a uniform directory for the child pair. -/
theorem nodeChild_directory (hS : SelectUniform select) (hF : FactorUniform factor) (hq : UnaryFn q)
    (hr : DirectoryNat r) (hc : DirectoryNat c) (hm : DirectoryNat m)
    (hWf : ∀ {shape : List Bool → List Bool} {block : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat block → DirectoryNat (fun x => Wf (shape x) (block x)))
    (hDf : ∀ {shape : List Bool → List Bool} {block : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat block → DirectoryNat (fun x => Df (shape x) (block x)))
    (hWb : DirectoryNat Wb) (hDb : DirectoryNat Db) :
    LayerDirectory (fun x => nodeChild select factor (q x) (r x) (c x) (m x) (Wf x) (Df x)
      (Wb x) (Db x)) :=
  degreeDispatch_directory
    (branch := fun x d => nodeArm select factor (q x) d (r x) (c x) (m x) (Wf x d) (Df x d))
    (fun {_ _} hf hb => nodeArm_directory hS hF (hq.comp hf) hb (hr.comp hf) (hc.comp hf)
      (hm.comp hf)
      (hWf hf hb) (hDf hf hb))
    hq hWb hDb ((DirectoryNat.constant 2).mul (recordWidth_directory hq))

/-- Padding all degree arms to one depth makes the child pair depth computable in unary. -/
theorem nodeChild_depth_unary (hq : UnaryFn q) (hDb : UnaryFn Db)
    (hD : ∀ x d, d < 2 ^ q x →
      (nodeArm select factor (q x) d (r x) (c x) (m x) (Wf x d) (Df x d)).depth ≤ Db x) :
    UnaryFn (fun x => (nodeChild select factor (q x) (r x) (c x) (m x) (Wf x) (Df x) (Wb x)
      (Db x)).depth) :=
  degreeDispatch_depth_unary
    (branch := fun x d => nodeArm select factor (q x) d (r x) (c x) (m x) (Wf x d)
      (Df x d)) hq hDb hD

end

end RelativizedClasses
