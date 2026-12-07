import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Eval
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Tarski

/-! # A specialized branch evaluates its signed real-root query -/

namespace RelativizedClasses.SturmProjectionBranch

open PolynomialSystems Polynomial

/-- After the polynomial preprocessing, one matching degree branch returns the signed root query. -/
theorem schedule_tarskiEval {R : Type*} [CommRing R] (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0)
    (B : SturmProjectionBranch) (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hm : B.leftDegree < B.capacity) (hn : B.rightDegree < B.capacity) (i : Fin B.capacity) :
    let p := a.specialize f
    let g := b.specialize f
    let tags := SymbolicSturmRow.tarskiTags p g
    let left := a.tarskiFirst b tags
    let right := a.tarskiSecond b tags
    let u := left.specialize f
    let v := right.specialize f
    SturmEndpointSignReads f left right B.leftDegree B.rightDegree B.capacity B.columns
      (S.contents input S.depth) B.base →
    u.natDegree < B.capacity → v.natDegree < B.capacity →
    (B.schedule S).circuit.eval input i =
      if u ≠ 0 ∧ u.natDegree = B.leftDegree ∧ v ≠ 0 ∧ v.natDegree = B.rightDegree then
        modularBit (determinantRealQuery p g : ZMod (2 ^ B.capacity)) i
      else false := by
  intro p g tags left right u v h hU hV
  have hLeft := SymbolicSturmRow.tarskiFirst_spec f a b ha hb hp
  have hRight := SymbolicSturmRow.tarskiSecond_spec f a b ha hb hp
  refine (B.schedule_endpointEval f left right hLeft.1 hRight.1 S input h hU hV hm hn i).trans ?_
  split
  · exact congrArg (fun x : ℤ => modularBit (x : ZMod (2 ^ B.capacity)) i)
      (SymbolicSturmRow.tarskiEndpointDifference_spec f a b ha hb hp)
  · rfl

end RelativizedClasses.SturmProjectionBranch
