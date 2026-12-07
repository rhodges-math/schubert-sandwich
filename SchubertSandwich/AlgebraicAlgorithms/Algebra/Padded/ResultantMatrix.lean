import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.DenseExponentFrame
import Mathlib.LinearAlgebra.Matrix.Block

/-! # Resultants with fixed radix matrix addresses -/

namespace PolynomialSystems

open MvPolynomial Matrix
open scoped Classical

variable {K : Type*} [CommRing K] {n : ℕ}

/-- A full dense matrix uses an identity on addresses outside the total-degree basis. -/
noncomputable def paddedAffineResultantMatrix (base : ℕ)
    (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ) (u : Option (Fin n) → K) :
    Matrix (Fin (base ^ n)) (Fin (base ^ n)) K := fun row col =>
  if hr : exponentAddressDegree n base row.val ≤ affineResultantDegree n d then
    if hc : exponentAddressDegree n base col.val ≤ affineResultantDegree n d then
      affineResultantMatrix f d u
        (truncatedExponentAtAddress row.val hr) (truncatedExponentAtAddress col.val hc)
    else 0
  else if exponentAddressDegree n base col.val ≤ affineResultantDegree n d then 0
  else if row = col then 1 else 0

/-- The dense coefficient matrix has the same determinant as the truncated basis. -/
theorem paddedAffineResultantMatrix_det {base : ℕ} (hb : 1 < base)
    (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ) (hD : affineResultantDegree n d < base)
    (u : Option (Fin n) → K) :
    (paddedAffineResultantMatrix base f d u).det = affineResultant f d u := by
  let p (i : Fin (base ^ n)) := exponentAddressDegree n base i.val ≤ affineResultantDegree n d
  let E := TruncatedExponent (Fin n) (affineResultantDegree n d)
  let I := {i : Fin (base ^ n) // ¬p i}
  let A : E ≃ {i : Fin (base ^ n) // p i} := truncatedExponentAddresses hb hD
  let e : E ⊕ I ≃ Fin (base ^ n) := (Equiv.sumCongr A (Equiv.refl I)).trans (Equiv.sumCompl p)
  let M := paddedAffineResultantMatrix base f d u
  have hp (x : E) : exponentAddressDegree n base (e (.inl x)).val ≤ affineResultantDegree n d :=
    (A x).property
  have hq (x : I) : ¬ exponentAddressDegree n base (e (.inr x)).val ≤ affineResultantDegree n d :=
    x.property
  have hleft (x : E) : exponentAtAddress base (e (.inl x)).val = x.val :=
    congrArg (fun z : E => z.val) (A.symm_apply_apply x)
  have hDecode (x : E) : truncatedExponentAtAddress (e (.inl x)).val (hp x) = x :=
    Subtype.ext (hleft x)
  have he : M.submatrix e e = fromBlocks (affineResultantMatrix f d u) 0 0 (1 : Matrix I I K) := by
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [Matrix.submatrix_apply, M, paddedAffineResultantMatrix, dite_eq_left (hp i),
          dite_eq_left (hp j), Matrix.fromBlocks_apply₁₁, hDecode]
      | inr j =>
        simp only [Matrix.submatrix_apply, M, paddedAffineResultantMatrix, dite_eq_left (hp i),
          dite_eq_right (hq j), Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    | inr i =>
      cases j with
      | inl j =>
        simp only [Matrix.submatrix_apply, M, paddedAffineResultantMatrix, dite_eq_right (hq i),
          ite_eq_left (hp j), Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      | inr j =>
        simp only [Matrix.submatrix_apply, M, paddedAffineResultantMatrix, dite_eq_right (hq i),
          ite_eq_right (hq j), e.injective.eq_iff, Sum.inr.injEq, Matrix.fromBlocks_apply₂₂,
            Matrix.one_apply]
  calc
    M.det = (M.submatrix e e).det := (Matrix.det_submatrix_equiv_self e M).symm
    _ = _ := by rw [he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, affineResultant]

end PolynomialSystems
