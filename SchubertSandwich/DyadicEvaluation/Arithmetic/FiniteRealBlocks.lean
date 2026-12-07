import SchubertSandwich.DyadicEvaluation.Arithmetic.RealJetBlocks
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.Matrix.Reindex

/-!
# Finite row-major realification

The canonical product-index real block representation is reindexed by the row-major finite
equivalence. This matches the natural matrix-state layout and preserves products and adjoints.
-/

namespace DyadicEvaluation

open RationalRotations
open scoped Matrix.Norms.Frobenius

/-- The standard real block representation with one finite row-major matrix index. -/
def complexRealFinMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (complexRealMatrix A)

/-- Finite row-major realification as a ring homomorphism. -/
def complexRealFinMatrixHom (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ :=
  (Matrix.reindexRingEquiv ℝ finProdFinEquiv).toRingHom.comp (complexRealMatrixHom (Fin n))


/-- A finite row-major realified entry decodes to its quotient and remainder block coordinates. -/
theorem complexRealFinMatrix_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin (2 * n)) :
    complexRealFinMatrix A i j =
      realBlockEntry (A i.modNat j.modNat).re (A i.modNat j.modNat).im i.divNat j.divNat := rfl

/-- The upper diagonal block recovers the original real entry. -/
theorem complexRealFinMatrix_re {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    complexRealFinMatrix A (finProdFinEquiv (0, i)) (finProdFinEquiv (0, j)) = (A i j).re := by
  change complexRealMatrix A (finProdFinEquiv.symm (finProdFinEquiv (0, i)))
    (finProdFinEquiv.symm (finProdFinEquiv (0, j))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- The lower off-diagonal block recovers the original imaginary entry. -/
theorem complexRealFinMatrix_im {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    complexRealFinMatrix A (finProdFinEquiv (1, i)) (finProdFinEquiv (0, j)) = (A i j).im := by
  change complexRealMatrix A (finProdFinEquiv.symm (finProdFinEquiv (1, i)))
    (finProdFinEquiv.symm (finProdFinEquiv (0, j))) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

/-- Every realified value or derivative component is the corresponding real or imaginary entry. -/
theorem realified_jet_component {ι : Type*} {n : ℕ}
    (J : SecondJet ι (Matrix (Fin n) (Fin n) ℂ)) (imag : Bool)
    (order : Fin 3) (u v : ι) (i j : Fin n) :
    jetComponent (matrixEntryJet (J.map complexRealFinMatrix)
      (finProdFinEquiv ((if imag then 1 else 0 : Fin 2), i))
      (finProdFinEquiv ((0 : Fin 2), j))) order u v =
      if imag then (jetComponent (matrixEntryJet J i j) order u v).im
      else (jetComponent (matrixEntryJet J i j) order u v).re := by
  cases imag <;> fin_cases order <;>
    simp only [jetComponent, matrixEntryJet, SecondJet.map, Bool.false_eq_true,
      ite_false, ite_true, complexRealFinMatrix_re, complexRealFinMatrix_im]

/-- Complex adjoint is ordinary transpose in row-major real block coordinates. -/
theorem complexRealFinMatrix_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    complexRealFinMatrix A.conjTranspose = (complexRealFinMatrix A).transpose := by
  ext i j
  change complexRealMatrix A.conjTranspose (finProdFinEquiv.symm i) (finProdFinEquiv.symm j) =
    complexRealMatrix A (finProdFinEquiv.symm j) (finProdFinEquiv.symm i)
  rw [complexRealMatrix_conjTranspose]
  rfl

/-- Canonical finite realification as a continuous real-linear target map. -/
noncomputable def complexRealFinMatrixCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ where
  toLinearMap := (Matrix.reindexLinearEquiv ℝ ℝ finProdFinEquiv finProdFinEquiv).toLinearMap.comp
    (complexRealMatrixCLM : Matrix (Fin n) (Fin n) ℂ →L[ℝ]
      Matrix (Fin 2 × Fin n) (Fin 2 × Fin n) ℝ).toLinearMap
  cont := by
    change Continuous (fun A : Matrix (Fin n) (Fin n) ℂ =>
      Matrix.reindex finProdFinEquiv finProdFinEquiv (complexRealMatrixCLM A))
    exact Continuous.matrix_reindex (ContinuousLinearMap.continuous _) _ _

/-- The continuous finite realification map has the canonical matrix entries. -/
theorem complexRealFinMatrixCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    complexRealFinMatrixCLM n A = complexRealFinMatrix A := by
  change Matrix.reindex finProdFinEquiv finProdFinEquiv (complexRealMatrixCLM A) = _
  rw [complexRealMatrixCLM_apply]
  rfl

/-- Finite row-major realification commutes with ordered matrix derivative products. -/
theorem complexRealFinJet_product {ι : Type*} {n : ℕ}
    (factors : List (SecondJet ι (Matrix (Fin n) (Fin n) ℂ))) :
    (jetProduct factors).map complexRealFinMatrix =
      jetProduct (factors.map fun a => a.map complexRealFinMatrix) :=
  jetProduct_map (complexRealFinMatrixHom n) factors

/-- Componentwise complex adjoints become componentwise real transposes. -/
theorem complexRealFinJet_adjoint {ι : Type*} {n : ℕ}
    (a : SecondJet ι (Matrix (Fin n) (Fin n) ℂ)) :
    (a.map star).map complexRealFinMatrix =
      (a.map complexRealFinMatrix).map Matrix.transpose := by
  apply SecondJet.ext
  · exact complexRealFinMatrix_conjTranspose _
  · intro i
    exact complexRealFinMatrix_conjTranspose _
  · intro i j
    exact complexRealFinMatrix_conjTranspose _

/-- Finite row-major realification commutes with first and second derivatives. -/
theorem secondJet_complexRealFinMatrix {ι E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (directions : ι → E) {f : E → Matrix (Fin n) (Fin n) ℂ}
    (hf : Differentiable ℝ f) (hf₂ : Differentiable ℝ (fderiv ℝ f)) (x : E) :
    secondJet directions (fun y => complexRealFinMatrix (f y)) x =
      (secondJet directions f x).map complexRealFinMatrix := by
  have hfun : (fun y => complexRealFinMatrix (f y)) =
      fun y => complexRealFinMatrixCLM n (f y) := by
    funext y
    exact (complexRealFinMatrixCLM_apply (f y)).symm
  have h := secondJet_linear_comp directions (complexRealFinMatrixCLM n) hf hf₂ x
  calc
    _ = secondJet directions (fun y => complexRealFinMatrixCLM n (f y)) x :=
      congrArg (fun g : E → Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ =>
        secondJet directions g x) hfun
    _ = _ := h
    _ = _ := by
      apply SecondJet.ext
      · exact complexRealFinMatrixCLM_apply _
      · intro i
        exact complexRealFinMatrixCLM_apply _
      · intro i j
        exact complexRealFinMatrixCLM_apply _

end DyadicEvaluation
