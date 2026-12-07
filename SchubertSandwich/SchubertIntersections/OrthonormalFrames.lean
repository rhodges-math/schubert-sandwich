import SchubertSandwich.SchubertIntersections.ForMathlib.GramSchmidt
import Mathlib.Topology.Instances.Matrix

/-!
# Continuous orthonormalization of independent frames

Normalized Gram–Schmidt vectors form the columns of a unitary matrix.
This matrix depends continuously on the original independent frame.

## Main definitions

* `gramMatrix` records normalized Gram–Schmidt vectors as columns.
* `orthonormalFrame` is its unitary value on an independent frame.

## Main results

* `continuous_orthonormalFrame` gives continuous orthonormalization.
-/

noncomputable section

namespace SchubertIntersections

universe u

variable {𝕜 : Type u} [RCLike 𝕜] {n : ℕ}

/-- The matrix whose columns are the normalized Gram–Schmidt vectors. -/
def gramMatrix (f : Fin n → EuclideanSpace 𝕜 (Fin n)) : Matrix (Fin n) (Fin n) 𝕜 :=
  fun i j => InnerProductSpace.gramSchmidtNormed 𝕜 f j i

/-- For an independent frame, the Gram matrix is the coordinate matrix of its orthonormal basis. -/
theorem gramMatrix_eq_toMatrix (f : Fin n → EuclideanSpace 𝕜 (Fin n))
    (hf : LinearIndependent 𝕜 f) :
    gramMatrix f = (EuclideanSpace.basisFun (Fin n) 𝕜).toBasis.toMatrix
      (InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := 𝕜)
        (E := EuclideanSpace 𝕜 (Fin n)) (ι := Fin n)
        (finrank_euclideanSpace (𝕜 := 𝕜) (ι := Fin n)) f) := by
  ext i j
  change InnerProductSpace.gramSchmidtNormed 𝕜 f j i =
    InnerProductSpace.gramSchmidtOrthonormalBasis (𝕜 := 𝕜)
      (E := EuclideanSpace 𝕜 (Fin n)) (ι := Fin n)
      (finrank_euclideanSpace (𝕜 := 𝕜) (ι := Fin n)) f j i
  have hnonzero : InnerProductSpace.gramSchmidtNormed 𝕜 f j ≠ 0 :=
    (InnerProductSpace.gramSchmidtNormed_linearIndependent (f := f) hf).ne_zero j
  have happly := InnerProductSpace.gramSchmidtOrthonormalBasis_apply
    (𝕜 := 𝕜) (E := EuclideanSpace 𝕜 (Fin n)) (ι := Fin n)
    (f := f) (i := j) (finrank_euclideanSpace (𝕜 := 𝕜) (ι := Fin n)) hnonzero
  exact congrArg (fun v : EuclideanSpace 𝕜 (Fin n) => v i) happly.symm

/-- Normalized Gram–Schmidt gives a unitary matrix from an independent frame. -/
theorem gramMatrix_mem_unitaryGroup (f : Fin n → EuclideanSpace 𝕜 (Fin n))
    (hf : LinearIndependent 𝕜 f) : gramMatrix f ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
  rw [gramMatrix_eq_toMatrix f hf]
  exact (EuclideanSpace.basisFun (Fin n) 𝕜).toMatrix_orthonormalBasis_mem_unitary _

/-- The unitary matrix obtained by orthonormalizing an independent frame. -/
def orthonormalFrame
    (f : {f : Fin n → EuclideanSpace 𝕜 (Fin n) // LinearIndependent 𝕜 f}) :
    Matrix.unitaryGroup (Fin n) 𝕜 :=
  ⟨gramMatrix f.val, gramMatrix_mem_unitaryGroup f.val f.prop⟩

/-- Orthonormalization is continuous on the space of independent frames. -/
theorem continuous_orthonormalFrame : Continuous (orthonormalFrame (𝕜 := 𝕜) (n := n)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  have hgj : Continuous
      (fun f : {f : Fin n → EuclideanSpace 𝕜 (Fin n) // LinearIndependent 𝕜 f} =>
        InnerProductSpace.gramSchmidtNormed 𝕜 f.val j) :=
    (InnerProductSpace.continuousOn_gramSchmidtNormed j).comp_continuous
      continuous_subtype_val fun f => f.prop
  exact (PiLp.continuous_apply (p := 2) (β := fun _ : Fin n => 𝕜) i).comp hgj

end SchubertIntersections
