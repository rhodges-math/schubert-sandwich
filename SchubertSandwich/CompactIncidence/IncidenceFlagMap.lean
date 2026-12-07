import SchubertSandwich.CompactIncidence.DiskImage
import SchubertSandwich.CompactIncidence.PhaseFrames
import SchubertSandwich.CompactIncidence.PolarSource
import SchubertSandwich.CompactIncidence.SchubertData
import SchubertSandwich.SchubertIntersections.FramedIntersections

/-!
# The compact-source flag map

The first word, transported by the prescribed first frame, is the represented
intersection flag. The two unitary incidence equations give its exact inverse
translates, including on source boundary strata.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties Schubert Schubert.FinPermutation SchubertIntersections
open scoped Classical

/-- The flag represented by the first compact word and the fixed first frame. -/
def incidenceSourceFlag {n : ℕ} (ρ : Matrix.unitaryGroup (Fin n) ℂ)
    (words : IncidenceWords n) (x : Fin words.dimension → ℝ) : CoordinateFlag ℂ n :=
  flagTransport n (Unitary.toUnits ρ, diskWordFlag words.first.get
    (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inl i))))

/-- The two compact incidence equations are exactly the inverse-flag equations. -/
theorem sourceFlag_inverseTargets {n : ℕ} (ρ : Matrix.unitaryGroup (Fin n) ℂ)
    (words : IncidenceWords n) (x : Fin words.dimension → ℝ)
    (G₂ G₃ : Matrix.unitaryGroup (Fin n) ℂ)
    (hW : incidenceMap (ρ : Matrix (Fin n) (Fin n) ℂ) words x =
      ((G₂ : Matrix (Fin n) (Fin n) ℂ), (G₃ : Matrix (Fin n) (Fin n) ℂ))) :
    flagTransport n ((Unitary.toUnits G₂)⁻¹, incidenceSourceFlag ρ words x) =
      diskWordFlag words.second.get
        (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inr (.inl i)))) ∧
    flagTransport n ((Unitary.toUnits G₃)⁻¹, incidenceSourceFlag ρ words x) =
      diskWordFlag words.third.get
        (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inr (.inr i)))) := by
  let z₁ := fun i => sourceDisks words x (occurrenceIndexEquiv words (.inl i))
  let z₂ := fun i => sourceDisks words x (occurrenceIndexEquiv words (.inr (.inl i)))
  let z₃ := fun i => sourceDisks words x (occurrenceIndexEquiv words (.inr (.inr i)))
  let V₁ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨diskWord words.first.get z₁, diskWord_mem_unitaryGroup _ _⟩
  let V₂ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨diskWord words.second.get z₂, diskWord_mem_unitaryGroup _ _⟩
  let V₃ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨diskWord words.third.get z₃, diskWord_mem_unitaryGroup _ _⟩
  let φ₂ := fun i => x (sourceIndexEquiv words (.inr (.inr (.inl i))))
  let φ₃ := fun i => x (sourceIndexEquiv words (.inr (.inr (.inr i))))
  have hfirst : incidenceSourceFlag ρ words x =
      matrixFlag ((ρ * V₁ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
        (Matrix.UnitaryGroup.det_isUnit (ρ * V₁)) :=
    matrixFlag_units_transport (Unitary.toUnits ρ) (diskWordUnit words.first.get z₁)
  have h₂ : (G₂ : Matrix (Fin n) (Fin n) ℂ) =
      ((ρ * V₁ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        phaseDiagonal φ₂ * star (V₂ : Matrix (Fin n) (Fin n) ℂ) := by
    have h := congrArg Prod.fst hW
    rw [incidenceMap_sourceDisks] at h
    exact h.symm
  have h₃ : (G₃ : Matrix (Fin n) (Fin n) ℂ) =
      ((ρ * V₁ : Matrix.unitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        phaseDiagonal φ₃ * star (V₃ : Matrix (Fin n) (Fin n) ℂ) := by
    have h := congrArg Prod.snd hW
    rw [incidenceMap_sourceDisks] at h
    exact h.symm
  constructor
  · rw [hfirst]
    exact inverse_flag_eq_of_incidence_phase G₂ (ρ * V₁) V₂ φ₂ h₂
  · rw [hfirst]
    exact inverse_flag_eq_of_incidence_phase G₃ (ρ * V₁) V₃ φ₃ h₃

/-- Every canonical source fiber represents a flag in the framed Schubert
intersection. -/
theorem incidenceSourceFlag.mem_intersection {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) (ρ : Matrix.unitaryGroup (Fin n) ℂ)
    (x : Fin (schubertWords u v w).dimension → ℝ)
    (G₂ G₃ : Matrix.unitaryGroup (Fin n) ℂ)
    (hW : incidenceMap (ρ : Matrix (Fin n) (Fin n) ℂ) (schubertWords u v w) x =
      ((G₂ : Matrix (Fin n) (Fin n) ℂ), (G₃ : Matrix (Fin n) (Fin n) ℂ))) :
    incidenceSourceFlag ρ (schubertWords u v w) x ∈
      framedSchubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
        (Unitary.toUnits ρ) (Unitary.toUnits G₂, Unitary.toUnits G₃) := by
  have htargets := sourceFlag_inverseTargets ρ (schubertWords u v w) x G₂ G₃ hW
  refine ⟨?_, ?_, ?_⟩
  · rw [incidenceSourceFlag, flagTransport_inv_mul]
    exact canonical_diskWordFlag_mem_schubertSet (u.trans Fin.revPerm) _
  · change flagTransport n ((Unitary.toUnits G₂)⁻¹,
      incidenceSourceFlag ρ (schubertWords u v w) x) ∈ schubertSet (v.trans Fin.revPerm)
    rw [htargets.1]
    exact canonical_diskWordFlag_mem_schubertSet (v.trans Fin.revPerm) _
  · change flagTransport n ((Unitary.toUnits G₃)⁻¹,
      incidenceSourceFlag ρ (schubertWords u v w) x) ∈ schubertSet w
    rw [htargets.2]
    exact canonical_diskWordFlag_mem_schubertSet w _

end CompactIncidence
