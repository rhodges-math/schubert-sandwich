import SchubertSandwich.FlagVarieties.Schubert.BorelAbsorption
import SchubertSandwich.FlagVarieties.Schubert.SignedSwap
import SchubertSandwich.FlagVarieties.Foundations.TypeA.MatrixBruhatDecompositionElementary

/-! # Multiplication of an ascending adjacent Bruhat double cell

Passing the middle upper factor through a simple representative leaves one
transvection. At an ascent, conjugating that transvection by the preceding
permutation keeps it upper triangular. This proves the ascending product rule.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.FinPermutation
open scoped Classical

variable {K : Type*} [Field K] {n : ℕ}

/-- A Bruhat double cell, with unit column weights absorbed into its Borel factors. -/
def borelDoubleCell (w : Equiv.Perm (Fin n)) : Set (Matrix (Fin n) (Fin n) K) :=
  {M | ∃ (b c : UpperUnits n K) (d : Fin n → Kˣ),
    M = b.val.val * monomialMatrix w d * c.val.val}

/-- An affine simple representative splits into its transported root and next monomial frame. -/
theorem monomial_simple_factor (w : Equiv.Perm (Fin n)) (d : Fin n → Kˣ)
    (a : AdjacentPosition n) (t : K) :
    monomialMatrix w d * simpleBruhatMatrix a t =
      Matrix.transvection (w a.left) (w a.right)
          (((d a.left * (d a.right)⁻¹ : Kˣ) : K) * t) *
        monomialMatrix (rightAdjacentSwap w a) (signedNextWeights a d) := by
  rw [simpleBruhat_eq_transvection, ← Matrix.mul_assoc,
    monomialMatrix_transvection, Matrix.mul_assoc, monomialMatrix_mul_signedSwap]

/-- Right multiplication by a simple affine representative advances an ascending double cell. -/
theorem borelDoubleCell_mul_simple {w : Equiv.Perm (Fin n)} {M : Matrix (Fin n) (Fin n) K}
    (hM : M ∈ borelDoubleCell w) (a : AdjacentPosition n)
    (ha : w a.left < w a.right) (t : K) :
    M * simpleBruhatMatrix a t ∈ borelDoubleCell (rightAdjacentSwap w a) := by
  obtain ⟨b, c, d, rfl⟩ := hM
  let τ := borelBruhatParameter a c t
  let c' := borelAbsorption a c t
  let T := Matrix.transvection (w a.left) (w a.right)
    (((d a.left * (d a.right)⁻¹ : Kˣ) : K) * τ)
  have hT : T.IsUpperTriangular :=
    FlagVarieties.Foundations.TypeA.upper_transvection ha _
  have hTunit : IsUnit T :=
    FlagVarieties.Foundations.TypeA.upper_transvection_isUnit ha _
  let Tunit : Matrix.GeneralLinearGroup (Fin n) K :=
    Matrix.GeneralLinearGroup.mk'' T ((Matrix.isUnit_iff_isUnit_det _).mp hTunit)
  let b' : UpperUnits n K := ⟨b.val * Tunit, by
    change (b.val.val * T).IsUpperTriangular
    exact b.prop.mul hT⟩
  refine ⟨b', c', signedNextWeights a d, ?_⟩
  have habs : c.val.val * simpleBruhatMatrix a t =
      simpleBruhatMatrix a τ * c'.val.val :=
    congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) K => g.val)
      (borelAbsorption_identity a c t)
  change (b.val.val * monomialMatrix w d * c.val.val) * simpleBruhatMatrix a t =
    (b.val.val * T) * monomialMatrix (rightAdjacentSwap w a) (signedNextWeights a d) *
      c'.val.val
  calc
    _ = b.val.val * (monomialMatrix w d *
        (c.val.val * simpleBruhatMatrix a t)) := by simp only [Matrix.mul_assoc]
    _ = b.val.val * (monomialMatrix w d * simpleBruhatMatrix a τ) * c'.val.val := by
      rw [habs]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [monomial_simple_factor]
      simp only [T, Matrix.mul_assoc]

end SchubertIntersections
