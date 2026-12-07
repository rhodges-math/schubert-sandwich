import SchubertSandwich.SchubertIntersections.FlagAction
import SchubertSandwich.SchubertIntersections.SchubertLoci
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Proper translated flag incidence

A closed flag locus and two varying translates form a closed incidence in
the product of a compact flag space with the matrix parameter space. Projection
to the translating matrices is therefore proper, including for empty fibers.

## Main definitions

* `threeFlagIncidence` is the incidence for three specified flag loci.
* `schubertIncidence` uses the Schubert orbit-closure point sets.

## Main results

* `isClosed_threeFlagIncidence` gives analytic closedness.
* `isProperMap_schubertIncidenceProjection` gives analytic properness for Schubert incidence.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

/-- Inverse-translate the flag by the first matrix parameter of ambient incidence. -/
def inverseTranslateSecond (n : ℕ) (x : CoordinateFlag ℂ n ×
    (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    CoordinateFlag ℂ n :=
  flagTransport n (x.2.1⁻¹, x.1)

/-- Inverse-translate the flag by the second matrix parameter of ambient incidence. -/
def inverseTranslateThird (n : ℕ) (x : CoordinateFlag ℂ n ×
    (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)) :
    CoordinateFlag ℂ n :=
  flagTransport n (x.2.2⁻¹, x.1)

/-- The first inverse-translated ambient flag varies continuously. -/
theorem continuous_inverseTranslateSecond (n : ℕ) : Continuous (inverseTranslateSecond n) := by
  have hc : Continuous (fun x : CoordinateFlag ℂ n ×
      (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) =>
      (x.2.1⁻¹, x.1)) := continuous_snd.fst.inv.prodMk continuous_fst
  exact (continuous_flagTransport n).comp hc

/-- The second inverse-translated ambient flag varies continuously. -/
theorem continuous_inverseTranslateThird (n : ℕ) : Continuous (inverseTranslateThird n) := by
  have hc : Continuous (fun x : CoordinateFlag ℂ n ×
      (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) =>
      (x.2.2⁻¹, x.1)) := continuous_snd.snd.inv.prodMk continuous_fst
  exact (continuous_flagTransport n).comp hc

/-- A flag in a fixed locus and in two independently translated loci. -/
def threeFlagIncidence {n : ℕ} (S₁ S₂ S₃ : Set (CoordinateFlag ℂ n)) :
    Set (CoordinateFlag ℂ n ×
      (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)) :=
  {x | x.1 ∈ S₁ ∧
    inverseTranslateSecond n x ∈ S₂ ∧ inverseTranslateThird n x ∈ S₃}

/-- The translated incidence of closed flag loci is analytically closed. -/
theorem isClosed_threeFlagIncidence {n : ℕ} {S₁ S₂ S₃ : Set (CoordinateFlag ℂ n)}
    (h₁ : IsClosed S₁) (h₂ : IsClosed S₂) (h₃ : IsClosed S₃) :
    IsClosed (threeFlagIncidence S₁ S₂ S₃) := by
  exact (h₁.preimage continuous_fst).inter
    ((h₂.preimage (continuous_inverseTranslateSecond n)).inter
      (h₃.preimage (continuous_inverseTranslateThird n)))

/-- Projection of translated closed flag incidence to its matrix parameters is proper. -/
theorem isProperMap_threeFlagIncidenceProjection {n : ℕ}
    {S₁ S₂ S₃ : Set (CoordinateFlag ℂ n)}
    (h₁ : IsClosed S₁) (h₂ : IsClosed S₂) (h₃ : IsClosed S₃) :
    IsProperMap (fun x : threeFlagIncidence S₁ S₂ S₃ => x.val.2) :=
  isProperMap_snd_of_compactSpace.restrict (isClosed_threeFlagIncidence h₁ h₂ h₃)

/-- The incidence of three Schubert orbit closures and two translating matrices. -/
def schubertIncidence {n : ℕ} (u v w : Equiv.Perm (Fin n)) :=
  threeFlagIncidence (schubertSet u) (schubertSet v) (schubertSet w)

/-- The Schubert incidence projection to its translating matrix pair. -/
def schubertIncidenceProjection {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (q : schubertIncidence u v w) :
    Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ := q.val.2

/-- Projection of complex Schubert incidence to the translating matrices is proper. -/
theorem isProperMap_schubertIncidenceProjection {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    IsProperMap (schubertIncidenceProjection u v w) :=
  isProperMap_threeFlagIncidenceProjection
    (isClosed_schubertSet u) (isClosed_schubertSet v) (isClosed_schubertSet w)

end SchubertIntersections
