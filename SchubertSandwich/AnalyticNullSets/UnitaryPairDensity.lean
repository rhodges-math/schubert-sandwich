import SchubertSandwich.AnalyticNullSets.UnitaryDensity

/-! # Complex polynomial density of unitary pairs

A polynomial in two disjoint sets of matrix-entry variables vanishing on every unitary
pair vanishes on all matrix pairs, and therefore is the zero polynomial.
-/

namespace AnalyticNullSets

open Set
open scoped Classical Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- The two sets of matrix entries as complex linear coordinates of a matrix pair. -/
noncomputable def matrixPairEntries : (Matrix ι ι ℂ × Matrix ι ι ℂ) →L[ℂ]
    ((ι × ι) ⊕ (ι × ι) → ℂ) :=
  ({ toFun := fun P => Sum.elim (fun ij => P.1 ij.1 ij.2) (fun ij => P.2 ij.1 ij.2)
     map_add' := by intro P Q; funext ij; cases ij <;> rfl
     map_smul' := by intro c P; funext ij; cases ij <;> rfl } :
    (Matrix ι ι ℂ × Matrix ι ι ℂ) →ₗ[ℂ] ((ι × ι) ⊕ (ι × ι) → ℂ)).toContinuousLinearMap

/-- A complex polynomial in two matrices vanishing on every unitary pair is zero. -/
theorem polynomial_eq_zero_on_unitary_pair (p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℂ)
    (hunitary : ∀ A ∈ Matrix.unitaryGroup ι ℂ, ∀ B ∈ Matrix.unitaryGroup ι ℂ,
      MvPolynomial.eval (Sum.elim (fun ij => A ij.1 ij.2) (fun ij => B ij.1 ij.2)) p = 0) :
    p = 0 := by
  have hanalytic := AnalyticOnNhd.eval_continuousLinearMap (𝕜 := ℂ)
    (matrixPairEntries (ι := ι)) p
  have hzero := entire_zero_on_unitary_pair hanalytic hunitary
  apply MvPolynomial.funext
  intro z
  let A : Matrix ι ι ℂ := Matrix.of fun i j => z (Sum.inl (i, j))
  let B : Matrix ι ι ℂ := Matrix.of fun i j => z (Sum.inr (i, j))
  have hentries : matrixPairEntries (A, B) = z := by
    funext ij
    cases ij <;> rfl
  have h := hzero A B
  have heval := congrArg (fun u => MvPolynomial.eval u p) hentries
  have hzeroEval : MvPolynomial.eval z p = 0 := heval.symm.trans h
  simpa only [map_zero] using hzeroEval

/-- A nonzero polynomial in two matrix-entry families is nonzero at some unitary pair. -/
theorem exists_unitary_pair_eval_ne_zero {p : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℂ}
    (hp : p ≠ 0) : ∃ A ∈ Matrix.unitaryGroup ι ℂ, ∃ B ∈ Matrix.unitaryGroup ι ℂ,
      MvPolynomial.eval (Sum.elim (fun ij => A ij.1 ij.2) (fun ij => B ij.1 ij.2)) p ≠ 0 := by
  by_contra hnot
  apply hp
  apply polynomial_eq_zero_on_unitary_pair
  intro A hA B hB
  by_contra hvalue
  exact hnot ⟨A, hA, B, hB, hvalue⟩

end AnalyticNullSets
