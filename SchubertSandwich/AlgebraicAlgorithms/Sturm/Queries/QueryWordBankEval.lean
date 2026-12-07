import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.QueryWordBank
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.DegreeDispatchTarski

/-! # Indexed exact Tarski answers from the prior sign profile -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- First word of the addressed query's workspace. -/
abbrev sturmQueryWordAddress (S : LayerSchedule) (q base : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) (query bit : ℕ) : ℕ :=
  query * (sturmDegreeDispatch (bitSource S.width) q base (columns 0)).width + bit

/-- When the projection signs encode the specialized rows and the degree bounds fit, the query word
gives the exact modular Tarski sum. -/
theorem sturmQueryWordBank_tarskiRead {R : Type*} [CommRing R] (f : R →+* ℝ) (a g
    : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hg : f g.denominator ≠ 0) (hp : a.specialize f ≠ 0)
    (S : LayerSchedule) (q t base : ℕ) (columns : ℕ → ℕ → SturmEndpointColumns)
    (input : Fin S.literalCount → Bool) (query : Fin (2 ^ t)) (bit : Fin (2 ^ q)) :
    let p := a.specialize f
    let test := g.specialize f
    let tags := SymbolicSturmRow.tarskiTags p test
    let left := a.tarskiFirst g tags
    let right := a.tarskiSecond g tags
    let T := sturmQueryWordBank S q t base columns
    (∀ arm : Fin (2 ^ (q + q)), SturmEndpointSignReads f left right (arm.val / 2 ^ q)
      (arm.val % 2 ^ q)
      (2 ^ q) (columns query.val arm.val) (S.contents input S.depth) base) →
    (left.specialize f).natDegree < 2 ^ q → (right.specialize f).natDegree < 2 ^ q →
    T.contents input T.depth (sturmQueryWordAddress S q base columns query.val bit.val) =
      modularBit (determinantRealQuery p test : ZMod (2 ^ (2 ^ q))) bit := by
  intro p test tags left right T h hLeft hRight
  let V := bitSource S.width
  let args : Fin V.literalCount → Bool := fun j => S.contents input S.depth j.val
  have hOld : V.contents args V.depth = S.contents input S.depth := sturmCopySource_contents S input
  refine (sturmQueryWordBank_read S q t base columns input query bit).trans ?_
  apply sturmDegreeDispatch_tarskiEval f a g ha hg hp V (columns query.val) args bit
  · intro arm
    rw [hOld]
    exact h arm
  · exact hLeft
  · exact hRight

end RelativizedClasses
