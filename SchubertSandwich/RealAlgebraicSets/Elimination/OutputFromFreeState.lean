import SchubertSandwich.RealAlgebraicSets.Elimination.BlockState
import SchubertSandwich.RealAlgebraicSets.Elimination.FormulaSignInvariant
import SchubertSandwich.PolynomialSystems.Elimination.FreeCoordinatePolynomial
import SchubertSandwich.RealAlgebraicSets.Elimination.OneVariableSignOutput

/-! # Start with the Boolean matrix and finish on the free real coordinate -/

namespace PolynomialSystems

open MvPolynomial Polynomial Set

/-- The initial state stores the original Boolean matrix and its atom polynomials. -/
def BlockState.ofFormula (input : RealQEFormula) : BlockState input.blocks where
  tests := input.atomCount
  polynomial := input.polynomial
  truth := fun x => input.formula.holds (fun i =>
    (input.sign i).holds (MvPolynomial.eval₂ (Int.castRingHom ℝ) x (input.polynomial i)))
  invariant := inputMatrix_constantOnSignComponents input.polynomial input.sign input.formula

/-- The free-coordinate tests preserve truth on every sign component. -/
theorem BlockState.freeConstantOnSignComponents (S : BlockState []) :
    ConstantOnSignComponents
      (fun i x => (freeCoordinatePolynomial (S.polynomial i)).eval₂ (Int.castRingHom ℝ) x)
      (fun x => S.truth (fun _ => x)) := by
  intro x y hy
  let f : ℝ → Fin 1 → ℝ := fun x _ => x
  let p := fun i => freeCoordinatePolynomial (S.polynomial i)
  let P := fun i x => (p i).eval₂ (Int.castRingHom ℝ) x
  let A := {z | ∀ i, SignType.sign (P i z) = SignType.sign (P i x)}
  let B := {z : Fin 1 → ℝ | ∀ i,
    SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) z (S.polynomial i)) =
      SignType.sign (MvPolynomial.eval₂ (Int.castRingHom ℝ) (f x) (S.polynomial i))}
  have hF : Continuous f := continuous_pi fun _ => continuous_id
  have hA : x ∈ A := fun _ => rfl
  have hAB : f '' A ⊆ B := by
    rintro _ ⟨z, hz, rfl⟩ i
    have h := hz i
    change SignType.sign ((p i).eval₂ (Int.castRingHom ℝ) z) =
      SignType.sign ((p i).eval₂ (Int.castRingHom ℝ) x) at h
    have hZ := congrArg SignType.sign (eval₂_freeCoordinatePolynomial (S.polynomial i) z)
    have hX := congrArg SignType.sign (eval₂_freeCoordinatePolynomial (S.polynomial i) x)
    exact hZ.symm.trans (h.trans hX)
  have hY := hF.continuousOn.image_connectedComponentIn_subset (s := A) hA
    (mem_image_of_mem f hy)
  exact S.invariant (f x) (f y) (connectedComponentIn_mono _ hAB hY)

/-- Select the output cells from the free-coordinate state. Every atom retains
its source polynomial and its derivative order. -/
theorem BlockState.exists_output (S : BlockState []) (D : ℕ)
    (hD : ∀ i, (S.polynomial i).totalDegree ≤ D) :
    ∃ output : RealQEOutput, (∀ x, output.holds x ↔ S.truth (fun _ => x)) ∧
      output.length ≤ 2 * (S.tests * (D + 1) * D) + 2 ∧
      output.flatten.length ≤ (2 * (S.tests * (D + 1) * D) + 2) * (S.tests * (D + 1)) ∧
      ∀ atom ∈ output.flatten, ∃ (i : Fin S.tests) (j : Fin (D + 1)),
        atom.polynomial = (derivative^[j.val]) (freeCoordinatePolynomial (S.polynomial i)) := by
  let p := fun i => freeCoordinatePolynomial (S.polynomial i)
  have h := exists_oneVariableSignOutput p
    (fun i => (natDegree_freeCoordinatePolynomial_le _).trans (hD i))
    (fun x => S.truth (fun _ => x)) (S.freeConstantOnSignComponents)
  simpa only [p, Fintype.card_fin] using h

end PolynomialSystems
