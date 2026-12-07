import SchubertSandwich.CompactIncidence.SourceCoordinates
import SchubertSandwich.RationalRotations.PolarCoordinates

/-! # Packing polar data into the prescribed incidence cube

The source index equivalence packs rotation radii, rotation angles,
and the two terminal phase blocks. Normalized polar coordinates reconstruct
every closed-disk parameter, including the zero parameter.
-/

noncomputable section

namespace CompactIncidence

open RationalRotations
open scoped Classical

/-- The complex disk parameters decoded from the polar source coordinates. -/
def sourceDisks {n : ℕ} (words : IncidenceWords n) (x : Fin words.dimension → ℝ) :
    Fin words.size → ℂ := fun i =>
  (x (sourceIndexEquiv words (.inl i)) : ℂ) *
    unitPhase (x (sourceIndexEquiv words (.inr (.inl i))))

/-- Pack normalized disk polar coordinates and the two terminal angle families. -/
def polarSource {n : ℕ} (words : IncidenceWords n) (z : Fin words.size → ℂ)
    (φ₂ φ₃ : Fin n → ℝ) : Fin words.dimension → ℝ := fun k =>
  match (sourceIndexEquiv words).symm k with
  | .inl i => ‖z i‖
  | .inr (.inl i) => polarAngle (z i)
  | .inr (.inr (.inl i)) => φ₂ i
  | .inr (.inr (.inr i)) => φ₃ i

/-- The first source block stores the disk radii. -/
@[simp] theorem polarSource_radius {n : ℕ} (words : IncidenceWords n)
    (z : Fin words.size → ℂ) (φ₂ φ₃ : Fin n → ℝ) (i : Fin words.size) :
    polarSource words z φ₂ φ₃ (sourceIndexEquiv words (.inl i)) = ‖z i‖ := by
  simp only [polarSource, Equiv.symm_apply_apply]

/-- The second source block stores the normalized disk angles. -/
@[simp] theorem polarSource_angle {n : ℕ} (words : IncidenceWords n)
    (z : Fin words.size → ℂ) (φ₂ φ₃ : Fin n → ℝ) (i : Fin words.size) :
    polarSource words z φ₂ φ₃ (sourceIndexEquiv words (.inr (.inl i))) = polarAngle (z i) := by
  simp only [polarSource, Equiv.symm_apply_apply]

/-- The third source block stores the second frame's terminal angles. -/
@[simp] theorem polarSource_secondPhase {n : ℕ} (words : IncidenceWords n)
    (z : Fin words.size → ℂ) (φ₂ φ₃ : Fin n → ℝ) (i : Fin n) :
    polarSource words z φ₂ φ₃ (sourceIndexEquiv words (.inr (.inr (.inl i)))) = φ₂ i := by
  simp only [polarSource, Equiv.symm_apply_apply]

/-- The fourth source block stores the third frame's terminal angles. -/
@[simp] theorem polarSource_thirdPhase {n : ℕ} (words : IncidenceWords n)
    (z : Fin words.size → ℂ) (φ₂ φ₃ : Fin n → ℝ) (i : Fin n) :
    polarSource words z φ₂ φ₃ (sourceIndexEquiv words (.inr (.inr (.inr i)))) = φ₃ i := by
  simp only [polarSource, Equiv.symm_apply_apply]

/-- Packing closed disks and unit-interval phases gives an closed source-cube point. -/
theorem polarSource_mem_Icc {n : ℕ} (words : IncidenceWords n)
    (z : Fin words.size → ℂ) (φ₂ φ₃ : Fin n → ℝ)
    (hz : ∀ i, ‖z i‖ ≤ 1) (hφ₂ : ∀ i, φ₂ i ∈ Set.Icc 0 1)
    (hφ₃ : ∀ i, φ₃ i ∈ Set.Icc 0 1) : polarSource words z φ₂ φ₃ ∈ Set.Icc 0 1 := by
  have hbound (k : Fin words.dimension) : polarSource words z φ₂ φ₃ k ∈ Set.Icc 0 1 := by
    obtain ⟨p, rfl⟩ := (sourceIndexEquiv words).surjective k
    cases p with
    | inl i =>
      rw [polarSource_radius]
      exact ⟨norm_nonneg _, hz i⟩
    | inr p =>
      cases p with
      | inl i =>
        rw [polarSource_angle]
        exact ⟨(polarAngle_mem _).1, (polarAngle_mem _).2.le⟩
      | inr p =>
        cases p with
        | inl i => rw [polarSource_secondPhase]; exact hφ₂ i
        | inr i => rw [polarSource_thirdPhase]; exact hφ₃ i
  exact ⟨fun k => (hbound k).1, fun k => (hbound k).2⟩

/-- The decoded disks reconstruct every packed complex parameter. -/
@[simp] theorem sourceDisks_polarSource {n : ℕ} (words : IncidenceWords n)
    (z : Fin words.size → ℂ) (φ₂ φ₃ : Fin n → ℝ) :
    sourceDisks words (polarSource words z φ₂ φ₃) = z := by
  funext i
  simp only [sourceDisks, polarSource_radius, polarSource_angle]
  exact norm_mul_exp_polarAngle (z i)

/-- The incidence map is the framed product of its decoded word and phase parameters. -/
theorem incidenceMap_sourceDisks {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ)
    (words : IncidenceWords n) (x : Fin words.dimension → ℝ) :
    incidenceMap ρ words x = frameIncidence ρ
      (diskWord words.first.get
        (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inl i))))
      (diskWord words.second.get
        (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inr (.inl i)))))
      (diskWord words.third.get
        (fun i => sourceDisks words x (occurrenceIndexEquiv words (.inr (.inr i)))))
      (phaseDiagonal (fun i => x (sourceIndexEquiv words (.inr (.inr (.inl i))))))
      (phaseDiagonal (fun i => x (sourceIndexEquiv words (.inr (.inr (.inr i)))))) := rfl

/-- Packing polar data gives exactly the specified three word frames and two terminal diagonals. -/
theorem incidenceMap_polarSource {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ)
    (words : IncidenceWords n) (z : Fin words.size → ℂ) (φ₂ φ₃ : Fin n → ℝ) :
    incidenceMap ρ words (polarSource words z φ₂ φ₃) = frameIncidence ρ
      (diskWord words.first.get (fun i => z (occurrenceIndexEquiv words (.inl i))))
      (diskWord words.second.get (fun i => z (occurrenceIndexEquiv words (.inr (.inl i)))))
      (diskWord words.third.get (fun i => z (occurrenceIndexEquiv words (.inr (.inr i)))))
      (phaseDiagonal φ₂) (phaseDiagonal φ₃) := by
  simp only [incidenceMap_sourceDisks, sourceDisks_polarSource,
    polarSource_secondPhase, polarSource_thirdPhase]

/-- Pack the three word parameter families in their prescribed occurrence order. -/
def occurrenceDisks {n : ℕ} (words : IncidenceWords n)
    (z₁ : Fin words.first.length → ℂ) (z₂ : Fin words.second.length → ℂ)
    (z₃ : Fin words.third.length → ℂ) : Fin words.size → ℂ := fun i =>
  Sum.elim z₁ (Sum.elim z₂ z₃) ((occurrenceIndexEquiv words).symm i)

/-- Reading a packed occurrence returns its specified word parameter. -/
@[simp] theorem occurrenceDisks_apply {n : ℕ} (words : IncidenceWords n)
    (z₁ : Fin words.first.length → ℂ) (z₂ : Fin words.second.length → ℂ)
    (z₃ : Fin words.third.length → ℂ)
    (p : Fin words.first.length ⊕ (Fin words.second.length ⊕ Fin words.third.length)) :
    occurrenceDisks words z₁ z₂ z₃ (occurrenceIndexEquiv words p) =
      Sum.elim z₁ (Sum.elim z₂ z₃) p := by
  simp only [occurrenceDisks, Equiv.symm_apply_apply]

/-- Three closed disk words and two unit-interval phase families have an cube preimage. -/
theorem exists_incidenceSource {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ)
    (words : IncidenceWords n) (z₁ : Fin words.first.length → ℂ)
    (z₂ : Fin words.second.length → ℂ) (z₃ : Fin words.third.length → ℂ)
    (φ₂ φ₃ : Fin n → ℝ) (h₁ : ∀ i, ‖z₁ i‖ ≤ 1) (h₂ : ∀ i, ‖z₂ i‖ ≤ 1)
    (h₃ : ∀ i, ‖z₃ i‖ ≤ 1) (hφ₂ : ∀ i, φ₂ i ∈ Set.Icc 0 1)
    (hφ₃ : ∀ i, φ₃ i ∈ Set.Icc 0 1) :
    ∃ x ∈ Set.Icc (0 : Fin words.dimension → ℝ) 1,
      sourceDisks words x = occurrenceDisks words z₁ z₂ z₃ ∧
        incidenceMap ρ words x = frameIncidence ρ (diskWord words.first.get z₁)
          (diskWord words.second.get z₂) (diskWord words.third.get z₃)
          (phaseDiagonal φ₂) (phaseDiagonal φ₃) := by
  have hbound (i : Fin words.size) : ‖occurrenceDisks words z₁ z₂ z₃ i‖ ≤ 1 := by
    obtain ⟨p, rfl⟩ := (occurrenceIndexEquiv words).surjective i
    rw [occurrenceDisks_apply]
    cases p with
    | inl i => exact h₁ i
    | inr p => cases p with
      | inl i => exact h₂ i
      | inr i => exact h₃ i
  refine ⟨polarSource words (occurrenceDisks words z₁ z₂ z₃) φ₂ φ₃,
    polarSource_mem_Icc words _ φ₂ φ₃ hbound hφ₂ hφ₃,
    sourceDisks_polarSource words _ φ₂ φ₃, ?_⟩
  simpa only [occurrenceDisks_apply, Sum.elim_inl, Sum.elim_inr] using
    incidenceMap_polarSource ρ words (occurrenceDisks words z₁ z₂ z₃) φ₂ φ₃

/-- Decoded disks and terminal diagonals determine the normalized coordinates
when all radial coordinates are positive. -/
theorem sourceCoordinates_injective {n : ℕ} (words : IncidenceWords n)
    {x y : Fin words.dimension → ℝ} (hx : ∀ k, x k ∈ Set.Ico 0 1)
    (hy : ∀ k, y k ∈ Set.Ico 0 1)
    (hxr : ∀ i, 0 < x (sourceIndexEquiv words (.inl i)))
    (hyr : ∀ i, 0 < y (sourceIndexEquiv words (.inl i)))
    (hdisks : sourceDisks words x = sourceDisks words y)
    (h₂ : phaseDiagonal (fun i => x (sourceIndexEquiv words (.inr (.inr (.inl i))))) =
      phaseDiagonal (fun i => y (sourceIndexEquiv words (.inr (.inr (.inl i))))))
    (h₃ : phaseDiagonal (fun i => x (sourceIndexEquiv words (.inr (.inr (.inr i))))) =
      phaseDiagonal (fun i => y (sourceIndexEquiv words (.inr (.inr (.inr i)))))) : x = y := by
  have hrotation (i : Fin words.size) :
      x (sourceIndexEquiv words (.inl i)) = y (sourceIndexEquiv words (.inl i)) ∧
      x (sourceIndexEquiv words (.inr (.inl i))) =
        y (sourceIndexEquiv words (.inr (.inl i))) := by
    apply polar_coordinates_unique (hxr i) (hyr i) (hx _) (hy _)
    exact congrFun hdisks i
  have hsecond (i : Fin n) : x (sourceIndexEquiv words (.inr (.inr (.inl i)))) =
      y (sourceIndexEquiv words (.inr (.inr (.inl i)))) := by
    apply angular_exp_injective (hx _) (hy _)
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) h₂
    simpa only [phaseDiagonal, Matrix.diagonal_apply_eq, unitPhase] using h
  have hthird (i : Fin n) : x (sourceIndexEquiv words (.inr (.inr (.inr i)))) =
      y (sourceIndexEquiv words (.inr (.inr (.inr i)))) := by
    apply angular_exp_injective (hx _) (hy _)
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) h₃
    simpa only [phaseDiagonal, Matrix.diagonal_apply_eq, unitPhase] using h
  funext k
  obtain ⟨p, rfl⟩ := (sourceIndexEquiv words).surjective k
  cases p with
  | inl i => exact (hrotation i).1
  | inr p => cases p with
    | inl i => exact (hrotation i).2
    | inr p => cases p with
      | inl i => exact hsecond i
      | inr i => exact hthird i

/-- The norm of a decoded disk parameter is its nonnegative source radius. -/
theorem sourceDisks_norm {n : ℕ} (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) (i : Fin words.size)
    (hi : 0 ≤ x (sourceIndexEquiv words (.inl i))) :
    ‖sourceDisks words x i‖ = x (sourceIndexEquiv words (.inl i)) :=
  norm_polar_parameter hi _

/-- Every interior source point decodes to nonzero parameters strictly inside the disks. -/
theorem sourceDisks_interior {n : ℕ} (words : IncidenceWords n)
    {x : Fin words.dimension → ℝ} (i : Fin words.size)
    (hx : 0 < x (sourceIndexEquiv words (.inl i)) ∧ x (sourceIndexEquiv words (.inl i)) < 1) :
    sourceDisks words x i ≠ 0 ∧ ‖sourceDisks words x i‖ < 1 := by
  have hnorm := sourceDisks_norm words x i hx.1.le
  refine ⟨norm_pos_iff.mp ?_, ?_⟩
  · rw [hnorm]
    exact hx.1
  · rw [hnorm]
    exact hx.2


end CompactIncidence
