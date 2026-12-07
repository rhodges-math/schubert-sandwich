import SchubertSandwich.RealAlgebraicSets.Elimination.BlockState

/-! # Adding signed tests preserves truth on connected sign components -/

namespace PolynomialSystems

open MvPolynomial Set

/-- Adding test columns refines the original sign regions and their connected components. -/
theorem ConstantOnSignComponents.of_subfamily {X ι κ : Type*} [TopologicalSpace X]
    {p : ι → X → ℝ} {q : κ → X → ℝ} {truth : X → Prop}
    (h : ConstantOnSignComponents p truth) (f : ι → κ)
    (hf : ∀ i x, q (f i) x = p i x) : ConstantOnSignComponents q truth := by
  intro x y hy
  refine h x y (connectedComponentIn_mono x ?_ hy)
  intro z hz i
  rw [← hf i z, ← hf i x]
  exact hz (f i)

/-- Keep all original columns first and append the tests needed by the following sign
computation. -/
noncomputable def BlockState.appendTests {blocks : List RealBlock} (S : BlockState blocks)
    {extra : ℕ} (tests : Fin extra → MvPolynomial (Fin (quantifiedVariableCount blocks + 1)) ℤ) :
    BlockState blocks where
  tests := S.tests + extra
  polynomial := Fin.addCases S.polynomial tests
  truth := S.truth
  invariant := S.invariant.of_subfamily (Fin.castAdd extra) (fun j x => by
    rw [Fin.addCases_left])

/-- Read an original test at its unchanged index in the prefix of the augmented state. -/
@[simp]
theorem BlockState.appendTests_original {blocks : List RealBlock} (S : BlockState blocks)
    {extra : ℕ} (tests : Fin extra → MvPolynomial (Fin (quantifiedVariableCount blocks + 1)) ℤ)
    (j : Fin S.tests) : (S.appendTests tests).polynomial (j.castAdd extra) = S.polynomial j := by
  simp [BlockState.appendTests]

/-- Read an appended test after the original test prefix. -/
@[simp]
theorem BlockState.appendTests_extra {blocks : List RealBlock} (S : BlockState blocks)
    {extra : ℕ} (tests : Fin extra → MvPolynomial (Fin (quantifiedVariableCount blocks + 1)) ℤ)
    (j : Fin extra) : (S.appendTests tests).polynomial (j.natAdd S.tests) = tests j := by
  simp [BlockState.appendTests]

end PolynomialSystems
