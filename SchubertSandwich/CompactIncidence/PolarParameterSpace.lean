import SchubertSandwich.CompactIncidence.PolarSource
import Mathlib.Topology.Instances.AddCircle.Real

/-! # Radial intervals and circles for polar parameters

The phase blocks are circles. The half-open representative is used only
to evaluate formulas, and arbitrary representatives give the same matrices.
The interior restriction is imposed only on the radial block.
-/

noncomputable section

namespace CompactIncidence

open Set

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The three rotation words are parametrized by closed radial intervals and circles,
followed by the two families of terminal phases. -/
abbrev PolarParameterSpace {n : ℕ} (words : IncidenceWords n) :=
  (Fin words.size → Icc (0 : ℝ) 1) ×
    UnitAddTorus (Fin words.size) × UnitAddTorus (Fin n) × UnitAddTorus (Fin n)

/-- The interior allows every phase, including the identity phase of each circle. -/
def polarParameterInterior {n : ℕ} (words : IncidenceWords n) :
    Set (PolarParameterSpace words) :=
  {ω | ∀ i, (ω.1 i : ℝ) ∈ Ioo 0 1}

/-- The unique phase representative in the half-open interval of one turn. -/
def normalizedAngle (θ : UnitAddCircle) : ℝ :=
  AddCircle.equivIco (1 : ℝ) 0 θ

/-- Normalized angles are in the half-open interval of one full turn. -/
theorem normalizedAngle_mem (θ : UnitAddCircle) : normalizedAngle θ ∈ Ico 0 1 := by
  simpa only [normalizedAngle, zero_add] using (AddCircle.equivIco (1 : ℝ) 0 θ).property

/-- Passing from a normalized real angle to its circle class preserves the representative. -/
theorem normalizedAngle_coe_of_mem {t : ℝ} (ht : t ∈ Ico 0 1) :
    normalizedAngle (t : UnitAddCircle) = t :=
  AddCircle.equivIco_coe_of_mem (by simpa only [zero_add] using ht)

/-- Taking the circle class of the normalized representative restores the angle. -/
@[simp] theorem circle_normalizedAngle (θ : UnitAddCircle) :
    (normalizedAngle θ : UnitAddCircle) = θ :=
  AddCircle.coe_equivIco

/-- Normalizing a real representative shifts it by an integer. -/
theorem normalizedAngle_coe_sub (t : ℝ) :
    ∃ k : ℤ, normalizedAngle (t : UnitAddCircle) = t + k := by
  have hz : ((normalizedAngle (t : UnitAddCircle) - t : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, circle_normalizedAngle, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  refine ⟨k, ?_⟩
  have he : (k : ℝ) = normalizedAngle (t : UnitAddCircle) - t := by
    simpa only [zsmul_eq_mul, mul_one] using hk
  exact (sub_eq_iff_eq_add.mp he.symm).trans (add_comm _ _)

/-- Evaluating the phase on its normalized representative agrees with any given lift. -/
@[simp] theorem unitPhase_normalizedAngle_coe (t : ℝ) :
    unitPhase (normalizedAngle (t : UnitAddCircle)) = unitPhase t := by
  obtain ⟨k, hk⟩ := normalizedAngle_coe_sub t
  rw [hk, unitPhase_add_int]

/-- Pack radii and normalized representatives of all phases into the lifted coordinate array. -/
def normalizedPolarLift {n : ℕ} (words : IncidenceWords n) (ω : PolarParameterSpace words) :
    Fin words.dimension → ℝ :=
  fun k => match (sourceIndexEquiv words).symm k with
    | .inl i => (ω.1 i : ℝ)
    | .inr (.inl i) => normalizedAngle (ω.2.1 i)
    | .inr (.inr (.inl i)) => normalizedAngle (ω.2.2.1 i)
    | .inr (.inr (.inr i)) => normalizedAngle (ω.2.2.2 i)

/-- Passing from a lifted cube to the polar parameter space identifies the angular endpoints. -/
def wrapPolarSource {n : ℕ} (words : IncidenceWords n) (x : Fin words.dimension → ℝ)
    (hx : x ∈ Icc 0 1) : PolarParameterSpace words :=
  (fun i => ⟨x (sourceIndexEquiv words (.inl i)), ⟨hx.1 _, hx.2 _⟩⟩,
    fun i => (x (sourceIndexEquiv words (.inr (.inl i))) : UnitAddCircle),
    fun i => (x (sourceIndexEquiv words (.inr (.inr (.inl i)))) : UnitAddCircle),
    fun i => (x (sourceIndexEquiv words (.inr (.inr (.inr i)))) : UnitAddCircle))

/-- The normalized representative array lies in the closed cube. -/
theorem normalizedPolarLift_mem_Icc {n : ℕ} (words : IncidenceWords n)
    (ω : PolarParameterSpace words) : normalizedPolarLift words ω ∈ Icc 0 1 := by
  have h (k : Fin words.dimension) : normalizedPolarLift words ω k ∈ Icc 0 1 := by
    obtain ⟨i, rfl⟩ := (sourceIndexEquiv words).surjective k
    rw [normalizedPolarLift, Equiv.symm_apply_apply]
    cases i with
    | inl i => exact (ω.1 i).prop
    | inr i =>
      cases i with
      | inl i => exact Ico_subset_Icc_self (normalizedAngle_mem _)
      | inr i => cases i <;> exact Ico_subset_Icc_self (normalizedAngle_mem _)
  exact ⟨fun k => (h k).1, fun k => (h k).2⟩

/-- A point with interior radii has every normalized coordinate in `[0,1)`. -/
theorem normalizedPolarLift_mem_Ico {n : ℕ} (words : IncidenceWords n)
    {ω : PolarParameterSpace words} (hω : ω ∈ polarParameterInterior words)
    (k : Fin words.dimension) :
    normalizedPolarLift words ω k ∈ Ico 0 1 := by
  obtain ⟨i, rfl⟩ := (sourceIndexEquiv words).surjective k
  rw [normalizedPolarLift, Equiv.symm_apply_apply]
  cases i with
  | inl i => exact Ioo_subset_Ico_self (hω i)
  | inr i =>
    cases i with
    | inl i => exact normalizedAngle_mem _
    | inr i => cases i <;> exact normalizedAngle_mem _

/-- This representative choice fixes the radial coordinate. -/
@[simp] theorem normalizedPolarLift_radius {n : ℕ} (words : IncidenceWords n)
    (ω : PolarParameterSpace words) (i : Fin words.size) :
    normalizedPolarLift words ω (sourceIndexEquiv words (.inl i)) = ω.1 i := by
  rw [normalizedPolarLift, Equiv.symm_apply_apply]

/-- The normalized representative wraps back to the original polar parameter. -/
@[simp] theorem wrapPolarSource_normalizedPolarLift {n : ℕ} (words : IncidenceWords n)
    (ω : PolarParameterSpace words) :
    wrapPolarSource words (normalizedPolarLift words ω)
      (normalizedPolarLift_mem_Icc words ω) = ω := by
  refine Prod.ext (funext fun i => Subtype.ext (normalizedPolarLift_radius words ω i))
    (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    funext i
    simp only [wrapPolarSource, normalizedPolarLift, Equiv.symm_apply_apply, circle_normalizedAngle]

/-- Normalizing the angular coordinates of a closed lift preserves its complex disk parameters. -/
@[simp] theorem sourceDisks_normalized_wrap {n : ℕ} (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) (hx : x ∈ Icc 0 1) :
    sourceDisks words (normalizedPolarLift words (wrapPolarSource words x hx)) =
      sourceDisks words x := by
  funext i
  simp only [sourceDisks, normalizedPolarLift, Equiv.symm_apply_apply, wrapPolarSource,
    unitPhase_normalizedAngle_coe]

/-- Normalizing the angular coordinates of a closed lift preserves both incidence matrices. -/
@[simp] theorem incidenceMap_normalized_wrap {n : ℕ} (words : IncidenceWords n)
    (ρ : Matrix (Fin n) (Fin n) ℂ) (x : Fin words.dimension → ℝ) (hx : x ∈ Icc 0 1) :
    incidenceMap ρ words (normalizedPolarLift words (wrapPolarSource words x hx)) =
      incidenceMap ρ words x := by
  rw [incidenceMap_sourceDisks, incidenceMap_sourceDisks, sourceDisks_normalized_wrap]
  simp only [normalizedPolarLift, Equiv.symm_apply_apply, wrapPolarSource, phaseDiagonal,
    unitPhase_normalizedAngle_coe]

/-- Normalizing a lift with half-open angular representatives preserves the
whole lift, including its radial endpoints. -/
theorem normalizedPolarLift_wrap_of_angle_Ico {n : ℕ} (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) (hx : x ∈ Icc 0 1)
    (hθ : ∀ i : Fin words.size ⊕ Fin n ⊕ Fin n, x (sourceIndexEquiv words (.inr i)) ∈ Ico 0 1) :
    normalizedPolarLift words (wrapPolarSource words x hx) = x := by
  funext k
  obtain ⟨i, rfl⟩ := (sourceIndexEquiv words).surjective k
  rw [normalizedPolarLift, Equiv.symm_apply_apply]
  cases i with
  | inl i => rfl
  | inr i =>
    cases i with
    | inl i => exact normalizedAngle_coe_of_mem (hθ _)
    | inr i => cases i <;> exact normalizedAngle_coe_of_mem (hθ _)

/-- A representative in the half-open cube is already normalized. -/
theorem normalizedPolarLift_wrap_of_mem_Ico {n : ℕ} (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) (hx : x ∈ Icc 0 1)
    (hθ : ∀ k, x k ∈ Ico 0 1) :
    normalizedPolarLift words (wrapPolarSource words x hx) = x :=
  normalizedPolarLift_wrap_of_angle_Ico words x hx (fun _ => hθ _)

end CompactIncidence
