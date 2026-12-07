import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.DispatchSelect
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.LeafDirectory

/-! # Directories and unary depth of the constant-one, select, small and append schedules -/

namespace RelativizedClasses

open Complexity

/-- The coefficient capacity of a scaled polynomial record has a binary directory. -/
theorem capacity_directory {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryNat (fun x => gaussianCoefficientCapacity (q x)) :=
  let N := DirectoryNat.twoPow hq
  (DirectoryNat.constant 2).mul (N.mul N)

/-- The constant record gate is addressable from the coefficient capacity and bit index. -/
theorem oneRecordGate_directory {Q i : List Bool → ℕ}
    (hcap : DirectoryNat (fun x => gaussianCoefficientCapacity (Q x))) (hi : DirectoryNat i) :
    DirectoryGate (fun x => oneRecordGate (Q x) (i x)) :=
  DirectoryGate.branch (hi.eq (DirectoryNat.constant 0)) (DirectoryGate.constant true)
    (DirectoryGate.test (hi.eq hcap))

section

variable {q : List Bool → ℕ}

/-- The small-degree branch circuit has a uniform directory. -/
theorem smallBranch_directory (hq : UnaryFn q) : LayerDirectory (fun x => smallBranch (q x)) := by
  let W := recordWidth_directory hq
  refine (LayerDirectory.source W).routeInto (LayerDirectory.source ((DirectoryNat.constant
    2).mul W)) ?_
  intro shape layer wire hf _ hw
  let W' := W.comp hf
  exact DirectoryGate.branch (hw.lt W') (DirectoryGate.copy hw)
    (oneRecordGate_directory ((capacity_directory hq).comp hf) (hw.sub W'))

/-- The small-degree branch has depth computable in unary from the word exponent. -/
theorem smallBranch_depth_unary : UnaryFn (fun x => (smallBranch (q x)).depth) :=
  (UnaryFn.const 1).of_eq (fun _ => rfl)

/-- A uniform found flag and two uniform factor circuits give a uniform child selector. -/
theorem foundSelect_directory {A B F : List Bool → LayerSchedule} {f : List Bool → ℕ}
    (hA : LayerDirectory A) (hB : LayerDirectory B) (hF : LayerDirectory F)
    (hq : UnaryFn q) (hf : DirectoryNat f) :
    LayerDirectory (fun x => foundSelect (A x) (B x) (F x) (q x) (f x)) := by
  let W := recordWidth_directory hq
  let two := DirectoryNat.constant 2
  refine ((hA.parallelPair hB).parallelPair hF).routeInto (wordMuxDirectory (two.mul W)) ?_
  intro shape layer wire hs _ hw
  let W' := W.comp hs
  let cap := (capacity_directory hq).comp hs
  let one := DirectoryNat.constant 1
  exact DirectoryGate.branch (hw.eq (DirectoryNat.constant 0))
    (DirectoryGate.copy ((two.mul W').add (hf.comp hs)))
    (DirectoryGate.branch (hw.lt (one.add (two.mul W'))) (DirectoryGate.copy (hw.sub one))
      (DirectoryGate.branch (hw.lt (one.add ((DirectoryNat.constant 3).mul W')))
        (oneRecordGate_directory cap ((hw.sub one).sub (two.mul W')))
        (oneRecordGate_directory cap ((hw.sub one).sub ((DirectoryNat.constant 3).mul W')))))

/-- Unary depths of both factor circuits and of the found flag give unary selector depth. -/
theorem foundSelect_depth_unary {A B F : List Bool → LayerSchedule} {f : List Bool → ℕ}
    (hA : UnaryFn (fun x => (A x).depth)) (hB : UnaryFn (fun x => (B x).depth))
    (hF : UnaryFn (fun x => (F x).depth)) :
    UnaryFn (fun x => (foundSelect (A x) (B x) (F x) (q x) (f x)).depth) :=
  routeIntoDepth_unary (parallelPairDepth_unary (parallelPairDepth_unary hA hB) hF)
    ((UnaryFn.const 3).of_eq (fun _ => rfl)) _

end

/-- Appending a uniform schedule to the carried input gives a uniform directory. -/
theorem appendSchedule_directory {sel : List Bool → LayerSchedule} {W : List Bool → ℕ}
    (hsel : LayerDirectory sel) (hW : DirectoryNat W) :
    LayerDirectory (fun x => appendSchedule (sel x) (W x)) :=
  (LayerDirectory.source hW).parallelPair hsel

/-- Appending the schedule preserves unary computability of its depth. -/
theorem appendSchedule_depth_unary {sel : List Bool → LayerSchedule} {W : List Bool → ℕ}
    (hsel : UnaryFn (fun x => (sel x).depth)) :
    UnaryFn (fun x => (appendSchedule (sel x) (W x)).depth) :=
  parallelPairDepth_unary ((UnaryFn.const 0).of_eq (fun _ => rfl)) hsel

end RelativizedClasses
