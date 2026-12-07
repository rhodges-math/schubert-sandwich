import SchubertSandwich.SchubertIntersections.PluckerPencilCritical
import SchubertSandwich.SchubertIntersections.IncidencePoints
import SchubertSandwich.SchubertIntersections.FinitePencilValues

/-! # The scalar parameter line at fixed translating matrices

Constant extension of the translating matrices gives a section of the matrix-pair
scheme over the polynomial base. Pulling the proper bad image back along that
section gives a closed subset of the affine line.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties
open Schubert.FinPermutation

/-- The constant translating pair as a section over the affine pencil-parameter line. -/
def pencilParameterLine {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Spec (CommRingCat.of (Polynomial ℂ)) ⟶ pairScheme (Polynomial ℂ) n :=
  pairPoint
    (Matrix.GeneralLinearGroup.map (Polynomial.C : ℂ →+* Polynomial ℂ) gh.1)
    (Matrix.GeneralLinearGroup.map (Polynomial.C : ℂ →+* Polynomial ℂ) gh.2)

/-- The constant translating-pair section preserves the polynomial parameter. -/
theorem pencilParameterLine_toSpec {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilParameterLine gh ≫ pairToSpec (Polynomial ℂ) n = 𝟙 _ :=
  pairPoint_toSpec _ _

/-- The Zariski-closed bad-value subset of the affine line for the fixed translating matrices. -/
def pencilBadValues {n : ℕ} (u v w : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Set (PrimeSpectrum (Polynomial ℂ)) :=
  (pencilParameterLine gh) ⁻¹' Set.range (pencilBadProjection u v w cut hdim)

/-- Properness of the bad-part projection makes its scalar-value pullback Zariski closed. -/
theorem isClosed_pencilBadValues {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    IsClosed (pencilBadValues u v w cut hdim gh) :=
  (isClosed_pencilBadImage u v w cut hdim).preimage (pencilParameterLine gh).continuous

/-- Complex scalar values whose evaluation prime belongs to the closed bad-value locus. -/
def pencilExceptionalValues {n : ℕ} (u v w : Equiv.Perm (Fin n)) (cut : Fin (n - 1))
    (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) : Set ℂ :=
  {t | PrimeSpectrum.comap (Polynomial.evalRingHom t) (⊥ : PrimeSpectrum ℂ) ∈
    pencilBadValues u v w cut hdim gh}

/-- Exceptional-value membership is precisely bad-image membership at the complex pencil point. -/
theorem pencilExceptionalValues_mem_iff {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) (t : ℂ) :
    t ∈ pencilExceptionalValues u v w cut hdim gh ↔
      (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t)) ≫ pencilParameterLine gh)
        (IsLocalRing.closedPoint ℂ) ∈ Set.range (pencilBadProjection u v w cut hdim) := by
  have hpoint : IsLocalRing.closedPoint ℂ = (⊥ : PrimeSpectrum ℂ) := Subsingleton.elim _ _
  rw [hpoint]
  rfl

end SchubertIntersections.AlgebraicIncidence
