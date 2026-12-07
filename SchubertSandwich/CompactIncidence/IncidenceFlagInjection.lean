import SchubertSandwich.CompactIncidence.IncidenceFlagMap

/-!
# No extra multiplicity in an interior compact source fiber

The represented flag determines all three disk-word flags. Open-disk word
injectivity determines their complex parameters. The two incidence equations
then determine the terminal phase diagonals, and normalized polar coordinates
recover every source coordinate.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties Schubert Schubert.FinPermutation SchubertIntersections
open scoped Classical

/-- The target and represented flag determine the normalized lift of a point
whose radial coordinates are strictly interior. -/
theorem incidenceSourceFlag.injective_on_normalized_fibers {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) (ρ : Matrix.unitaryGroup (Fin n) ℂ)
    {x y : Fin (schubertWords u v w).dimension → ℝ}
    (hx : ∀ k, x k ∈ Set.Ico 0 1) (hy : ∀ k, y k ∈ Set.Ico 0 1)
    (hxr : ∀ i : Fin (schubertWords u v w).size,
      0 < x (sourceIndexEquiv (schubertWords u v w) (.inl i)))
    (hyr : ∀ i : Fin (schubertWords u v w).size,
      0 < y (sourceIndexEquiv (schubertWords u v w) (.inl i)))
    (hW : incidenceMap (ρ : Matrix (Fin n) (Fin n) ℂ) (schubertWords u v w) x =
      incidenceMap (ρ : Matrix (Fin n) (Fin n) ℂ) (schubertWords u v w) y)
    (hflag : incidenceSourceFlag ρ (schubertWords u v w) x =
      incidenceSourceFlag ρ (schubertWords u v w) y) : x = y := by
  let words := schubertWords u v w
  change incidenceSourceFlag ρ words x = incidenceSourceFlag ρ words y at hflag
  have hunit := incidenceMap_mem_unitaryGroup ρ.prop words x
  let G₂ : Matrix.unitaryGroup (Fin n) ℂ := ⟨(incidenceMap ρ.val words x).1, hunit.1⟩
  let G₃ : Matrix.unitaryGroup (Fin n) ℂ := ⟨(incidenceMap ρ.val words x).2, hunit.2⟩
  have hWx : incidenceMap ρ.val words x = (G₂.val, G₃.val) := rfl
  have hWy : incidenceMap ρ.val words y = (G₂.val, G₃.val) := hW.symm.trans hWx
  have hinvx := sourceFlag_inverseTargets ρ words x G₂ G₃ hWx
  have hinvy := sourceFlag_inverseTargets ρ words y G₂ G₃ hWy
  have hfirst : diskWordFlag words.first.get
      (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inl i))) =
      diskWordFlag words.first.get
        (fun i => sourceDisks words y (occurrenceIndexEquiv words (.inl i))) := by
    have h := congrArg (fun P : CoordinateFlag ℂ n =>
      flagTransport n ((Unitary.toUnits ρ)⁻¹, P)) hflag
    simpa only [incidenceSourceFlag, flagTransport_inv_mul] using h
  have hsecond : diskWordFlag words.second.get
      (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inr (.inl i)))) =
      diskWordFlag words.second.get
        (fun i => sourceDisks words y (occurrenceIndexEquiv words (.inr (.inl i)))) := by
    have h := congrArg (fun P : CoordinateFlag ℂ n =>
      flagTransport n ((Unitary.toUnits G₂)⁻¹, P)) hflag
    rwa [hinvx.1, hinvy.1] at h
  have hthird : diskWordFlag words.third.get
      (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inr (.inr i)))) =
      diskWordFlag words.third.get
        (fun i => sourceDisks words y (occurrenceIndexEquiv words (.inr (.inr i)))) := by
    have h := congrArg (fun P : CoordinateFlag ℂ n =>
      flagTransport n ((Unitary.toUnits G₃)⁻¹, P)) hflag
    rwa [hinvx.2, hinvy.2] at h
  have hdisks₁ := canonical_diskWordFlag_eq_imp_eq (u.trans Fin.revPerm)
    (fun i => sourceDisks_interior words (occurrenceIndexEquiv words (.inl i)) ⟨hxr _, (hx _).2⟩)
    (fun i => sourceDisks_interior words (occurrenceIndexEquiv words (.inl i))
      ⟨hyr _, (hy _).2⟩) hfirst
  have hdisks₂ := canonical_diskWordFlag_eq_imp_eq (v.trans Fin.revPerm)
    (fun i => sourceDisks_interior words (occurrenceIndexEquiv words (.inr (.inl i)))
      ⟨hxr _, (hx _).2⟩)
    (fun i => sourceDisks_interior words (occurrenceIndexEquiv words (.inr (.inl i)))
      ⟨hyr _, (hy _).2⟩) hsecond
  have hdisks₃ := canonical_diskWordFlag_eq_imp_eq w
    (fun i => sourceDisks_interior words (occurrenceIndexEquiv words (.inr (.inr i)))
      ⟨hxr _, (hx _).2⟩)
    (fun i => sourceDisks_interior words (occurrenceIndexEquiv words (.inr (.inr i)))
      ⟨hyr _, (hy _).2⟩) hthird
  have hdisks : sourceDisks words x = sourceDisks words y := by
    funext i
    obtain ⟨p, rfl⟩ := (occurrenceIndexEquiv words).surjective i
    cases p with
    | inl i => exact congrFun hdisks₁ i
    | inr p => cases p with
      | inl i => exact congrFun hdisks₂ i
      | inr i => exact congrFun hdisks₃ i
  let V₁ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨diskWord words.first.get
      (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inl i))),
        diskWord_mem_unitaryGroup _ _⟩
  let V₂ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨diskWord words.second.get
      (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inr (.inl i)))),
        diskWord_mem_unitaryGroup _ _⟩
  let V₃ : Matrix.unitaryGroup (Fin n) ℂ :=
    ⟨diskWord words.third.get
      (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inr (.inr i)))),
        diskWord_mem_unitaryGroup _ _⟩
  rw [incidenceMap_sourceDisks, incidenceMap_sourceDisks, ← hdisks] at hW
  have h₂ : ρ * V₁ * (phaseDiagonalUnit (fun i =>
      x (sourceIndexEquiv words (.inr (.inr (.inl i)))))).val * V₂⁻¹ =
      ρ * V₁ * (phaseDiagonalUnit (fun i =>
        y (sourceIndexEquiv words (.inr (.inr (.inl i)))))).val * V₂⁻¹ := by
    apply Subtype.ext
    exact congrArg Prod.fst hW
  have h₃ : ρ * V₁ * (phaseDiagonalUnit (fun i =>
      x (sourceIndexEquiv words (.inr (.inr (.inr i)))))).val * V₃⁻¹ =
      ρ * V₁ * (phaseDiagonalUnit (fun i =>
        y (sourceIndexEquiv words (.inr (.inr (.inr i)))))).val * V₃⁻¹ := by
    apply Subtype.ext
    exact congrArg Prod.snd hW
  have hD₂ := mul_left_cancel (mul_right_cancel h₂)
  have hD₃ := mul_left_cancel (mul_right_cancel h₃)
  exact sourceCoordinates_injective words hx hy hxr hyr hdisks
    (congrArg (fun D : Matrix.unitaryGroup (Fin n) ℂ => D.val) hD₂)
    (congrArg (fun D : Matrix.unitaryGroup (Fin n) ℂ => D.val) hD₃)

end CompactIncidence
