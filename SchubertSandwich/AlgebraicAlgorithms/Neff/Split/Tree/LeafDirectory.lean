import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.Leaf
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.MagnitudeDirectory
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.ComposedDepth

/-! # Directory and unary depth of the leaf schedule -/

namespace RelativizedClasses

open Complexity

section

variable {q : List Bool → ℕ}

/-- The scaled polynomial record width has a binary directory. -/
theorem recordWidth_directory (hq : UnaryFn q) :
    DirectoryNat (fun x => scaledPolynomialRecordWidth (q x)) :=
  let N := DirectoryNat.twoPow hq
  ((DirectoryNat.constant 2).mul (N.mul N)).add N

/-- The split leaf record width has a binary directory. -/
theorem leafWidth_directory (hq : UnaryFn q) :
    DirectoryNat (fun x => neffRealSplitRecordWidth (q x)) :=
  (DirectoryNat.constant 1).add ((DirectoryNat.constant 3).mul (DirectoryNat.twoPow hq))

/-- The linear coefficient test has a uniform connection directory. -/
theorem leafCoeffOneArm_directory (hq : UnaryFn q) :
    LayerDirectory (fun x => leafCoeffOneArm (q x)) := by
  refine (LayerDirectory.source (recordWidth_directory hq)).routeInto
    (balancedDisjunctionDirectory hq) ?_
  intro shape layer wire hf _ hw
  exact DirectoryGate.copy (((DirectoryNat.twoPow hq).comp hf).add hw)

/-- The higher coefficient test has a uniform connection directory. -/
theorem leafHighArm_directory (hq : UnaryFn q) :
    LayerDirectory (fun x => leafHighArm (q x)) := by
  refine (LayerDirectory.source (recordWidth_directory hq)).routeInto
    (balancedDisjunctionDirectory ((UnaryFn.const 2).mul hq)) ?_
  intro shape layer wire hf _ hw
  let low := (DirectoryNat.constant 2).mul ((DirectoryNat.twoPow hq).comp hf)
  exact DirectoryGate.branch (low.le hw) (DirectoryGate.copy hw) (DirectoryGate.constant false)

/-- The constant-coefficient negation has a uniform connection directory. -/
theorem leafNegArm_directory (hq : UnaryFn q) :
    LayerDirectory (fun x => leafNegArm (q x)) := by
  refine (LayerDirectory.source (recordWidth_directory hq)).routeInto
    (signedNegationDirectory hq) ?_
  intro shape layer wire hf _ hw
  exact DirectoryGate.copy hw

/-- The frame storing the leaf tests and negated word has a uniform directory. -/
theorem leafFrame_directory (hq : UnaryFn q) :
    LayerDirectory (fun x => leafFrame (q x)) :=
  (leafCoeffOneArm_directory hq).parallelPair ((leafHighArm_directory hq).parallelPair
    ((leafNegArm_directory hq).parallelPair (LayerDirectory.source (recordWidth_directory hq))))

/-- The leaf extractor has a uniform connection directory. -/
theorem leafSchedule_directory (hq : UnaryFn q) :
    LayerDirectory (fun x => leafSchedule (q x)) := by
  refine (leafFrame_directory hq).routeInto (wordMuxDirectory (leafWidth_directory hq)) ?_
  intro shape layer wire hf _ hw
  let N := (DirectoryNat.twoPow hq).comp hf
  let R := (leafWidth_directory hq).comp hf
  let neg := (signedNegationDirectory hq).resultCount.comp hf
  let cap := (DirectoryNat.constant 2).mul (N.mul N)
  let zero := DirectoryNat.constant 0
  let one := DirectoryNat.constant 1
  let two := DirectoryNat.constant 2
  let m := (hw.sub one).sub R
  have right : DirectoryGate (fun x => leafRightGate (q (shape x)) ((wire x - 1) -
      neffRealSplitRecordWidth (q (shape x)))) :=
    DirectoryGate.branch (m.eq zero) (DirectoryGate.copy zero)
      (DirectoryGate.branch (m.lt (one.add N)) (DirectoryGate.conj zero (one.add m))
        (DirectoryGate.branch (m.lt (one.add (two.mul N))) (DirectoryGate.constant false)
          (DirectoryGate.conj zero (((two.add neg).add cap).add ((m.sub one).sub (two.mul N))))))
  exact DirectoryGate.branch (hw.eq zero) (DirectoryGate.copy one)
    (DirectoryGate.branch (hw.lt (one.add R)) (DirectoryGate.constant false) right)

/-- The leaf extractor's depth can be computed in unary. -/
theorem leafSchedule_depth_unary (hq : UnaryFn q) :
    UnaryFn (fun x => (leafSchedule (q x)).depth) := by
  have src : ∀ W : List Bool → ℕ, UnaryFn (fun x => (bitSource (W x)).depth) :=
    fun _ => (UnaryFn.const 0).of_eq (fun _ => rfl)
  have a1 : UnaryFn (fun x => (leafCoeffOneArm (q x)).depth) :=
    routeIntoDepth_unary (A := fun x => bitSource (scaledPolynomialRecordWidth (q x)))
      (B := fun x => balancedDisjunction (q x)) (src _) (hq.of_eq (fun _ => rfl)) _
  have a2 : UnaryFn (fun x => (leafHighArm (q x)).depth) :=
    routeIntoDepth_unary (A := fun x => bitSource (scaledPolynomialRecordWidth (q x)))
      (B := fun x => balancedDisjunction (2 * q x)) (src _)
      (((UnaryFn.const 2).mul hq).of_eq (fun _ => rfl)) _
  have sub : UnaryFn (fun x => ((wordSubtractSchedule (q x)).carryAlong (2 ^ q x)).depth) :=
    (((UnaryFn.const 2).mul hq).add (UnaryFn.const 10)).of_eq
      (fun x => (PolynomialSystems.Berkowitz.wordSubtractSchedule_depth (q x)).symm)
  have neg : UnaryFn (fun x => (signedNegationFrame (q x)).depth) :=
    routeIntoDepth_unary (A := fun x => bitSource (2 ^ q x))
      (B := fun x => (wordSubtractSchedule (q x)).carryAlong (2 ^ q x)) (src _) sub _
  have a3 : UnaryFn (fun x => (leafNegArm (q x)).depth) :=
    routeIntoDepth_unary (A := fun x => bitSource (scaledPolynomialRecordWidth (q x)))
      (B := fun x => signedNegationFrame (q x)) (src _) neg _
  have p3 : UnaryFn (fun x => (leafLowPair (q x)).depth) :=
    parallelPairDepth_unary (A := fun x => leafNegArm (q x))
      (B := fun x => bitSource (scaledPolynomialRecordWidth (q x))) a3 (src _)
  have p2 : UnaryFn (fun x => (leafRest (q x)).depth) :=
    parallelPairDepth_unary (A := fun x => leafHighArm (q x)) (B := fun x => leafLowPair
      (q x)) a2 p3
  have p1 : UnaryFn (fun x => (leafFrame (q x)).depth) :=
    parallelPairDepth_unary (A := fun x => leafCoeffOneArm (q x)) (B := fun x => leafRest
      (q x)) a1 p2
  exact routeIntoDepth_unary (A := fun x => leafFrame (q x))
    (B := fun x => wordMuxSchedule (neffRealSplitRecordWidth (q x))) p1
    ((UnaryFn.const 3).of_eq (fun _ => rfl)) _

end

end RelativizedClasses
