import SchubertSandwich.CompactIncidence.IncidenceFlagMap

/-!
# Every framed intersection flag has a compact source lift

Closed disk-word coverage gives the three unitary frames. The two exact flag
relations give their unique normalized terminal phases. Packing these genuine
parameters gives a point in the prescribed source cube with the desired
incidence target and the original represented flag.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties Schubert Schubert.FinPermutation SchubertIntersections
open scoped Classical

/-- Every framed Schubert intersection flag lifts to an ordinary closed-source fiber. -/
theorem exists_source_of_intersection {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) (ρ : Matrix.unitaryGroup (Fin n) ℂ)
    (G₂ G₃ : Matrix.unitaryGroup (Fin n) ℂ)
    (P : framedSchubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
      (Unitary.toUnits ρ) (Unitary.toUnits G₂, Unitary.toUnits G₃)) :
    ∃ x ∈ Set.Icc (0 : Fin (schubertWords u v w).dimension → ℝ) 1,
      incidenceMap (ρ : Matrix (Fin n) (Fin n) ℂ) (schubertWords u v w) x =
        ((G₂ : Matrix (Fin n) (Fin n) ℂ), (G₃ : Matrix (Fin n) (Fin n) ℂ)) ∧
      incidenceSourceFlag ρ (schubertWords u v w) x = P.val := by
  let words := schubertWords u v w
  obtain ⟨z₁, hz₁, hflag₁⟩ := exists_canonical_closed_diskWordFlag (u.trans Fin.revPerm) P.prop.1
  obtain ⟨z₂, hz₂, hflag₂⟩ := exists_canonical_closed_diskWordFlag (v.trans Fin.revPerm) P.prop.2.1
  obtain ⟨z₃, hz₃, hflag₃⟩ := exists_canonical_closed_diskWordFlag w P.prop.2.2
  let V₁ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨diskWord words.first.get z₁, diskWord_mem_unitaryGroup _ _⟩
  let V₂ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨diskWord words.second.get z₂, diskWord_mem_unitaryGroup _ _⟩
  let V₃ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨diskWord words.third.get z₃, diskWord_mem_unitaryGroup _ _⟩
  let U := ρ * V₁
  have htransport : flagTransport n (Unitary.toUnits ρ, diskWordFlag words.first.get z₁) =
      matrixFlag (U : Matrix (Fin n) (Fin n) ℂ) (Matrix.UnitaryGroup.det_isUnit U) :=
    matrixFlag_units_transport (Unitary.toUnits ρ) (diskWordUnit words.first.get z₁)
  have hUflag : matrixFlag (U : Matrix (Fin n) (Fin n) ℂ)
      (Matrix.UnitaryGroup.det_isUnit U) = P.val := by
    rw [← htransport]
    change flagTransport n (Unitary.toUnits ρ,
      diskWordFlag (canonicalReducedWord (u.trans Fin.revPerm)).get z₁) = P.val
    rw [hflag₁, flagTransport_mul_inv]
  have h₂flag : flagTransport n ((Unitary.toUnits G₂)⁻¹,
      matrixFlag (U : Matrix (Fin n) (Fin n) ℂ) (Matrix.UnitaryGroup.det_isUnit U)) =
      matrixFlag (V₂ : Matrix (Fin n) (Fin n) ℂ) (Matrix.UnitaryGroup.det_isUnit V₂) := by
    rw [hUflag]
    exact hflag₂.symm
  have h₃flag : flagTransport n ((Unitary.toUnits G₃)⁻¹,
      matrixFlag (U : Matrix (Fin n) (Fin n) ℂ) (Matrix.UnitaryGroup.det_isUnit U)) =
      matrixFlag (V₃ : Matrix (Fin n) (Fin n) ℂ) (Matrix.UnitaryGroup.det_isUnit V₃) := by
    rw [hUflag]
    exact hflag₃.symm
  obtain ⟨φ₂, hφ₂, _⟩ := exists_unique_normalized_incidence_phase G₂ U V₂ h₂flag
  obtain ⟨φ₃, hφ₃, _⟩ := exists_unique_normalized_incidence_phase G₃ U V₃ h₃flag
  obtain ⟨x, hx, hdisks, hmap⟩ := exists_incidenceSource (ρ : Matrix (Fin n) (Fin n) ℂ)
    words z₁ z₂ z₃ φ₂ φ₃ hz₁ hz₂ hz₃
    (fun i => ⟨(hφ₂.1 i).1, (hφ₂.1 i).2.le⟩)
    (fun i => ⟨(hφ₃.1 i).1, (hφ₃.1 i).2.le⟩)
  refine ⟨x, hx, ?_, ?_⟩
  · apply hmap.trans
    exact Prod.ext hφ₂.2.symm hφ₃.2.symm
  · have hfirstDisks : (fun i : Fin words.first.length =>
        sourceDisks words x (occurrenceIndexEquiv words (.inl i))) = z₁ := by
      funext i
      exact (congrFun hdisks (occurrenceIndexEquiv words (.inl i))).trans
        (occurrenceDisks_apply words z₁ z₂ z₃ (.inl i))
    change flagTransport n (Unitary.toUnits ρ, diskWordFlag words.first.get
      (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inl i)))) = P.val
    rw [hfirstDisks]
    change flagTransport n (Unitary.toUnits ρ,
      diskWordFlag (canonicalReducedWord (u.trans Fin.revPerm)).get z₁) = P.val
    rw [hflag₁, flagTransport_mul_inv]

end CompactIncidence
