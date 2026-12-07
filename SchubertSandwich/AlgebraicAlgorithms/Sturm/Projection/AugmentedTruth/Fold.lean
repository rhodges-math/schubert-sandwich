import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Rows
import SchubertSandwich.AlgebraicAlgorithms.Algebra.NamedBlockTruth

/-! # Quantifier truth from the occupied rows of finite chart banks -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

variable {m n d capacity : ℕ}

/-- The preceding state receives exactly its test signs, in the original column order. -/
def samplingRecoveredInputProfile (m n d : ℕ) (read : ℕ → Bool) (row : ℕ) :
    Fin m → SignType :=
  fun i => samplingRecoveredRowSign (n := n) (d := d) read row (.inr (some (some i)))

/-- The immutable chart address and the decoded derivatives give the full root name. -/
def samplingRecoveredRowName (s : SamplingShape m n d) (read : ℕ → Bool) (row : ℕ) :
    SamplingRootName m n d :=
  (s, fun j => samplingRecoveredRowSign (m := m) (n := n) (d := d) read row (.inl j))

private def samplingRecoveredSlots (m n d capacity : ℕ) :
    List (SamplingShape m n d × Fin capacity) :=
  List.ofFn ((samplingShapeOrdinal m n d).prod (FiniteOrdinal.fin capacity)).index.symm

private theorem mem_samplingRecoveredSlots (s : SamplingShape m n d) (row : Fin capacity) :
    (s, row) ∈ samplingRecoveredSlots m n d capacity := by
  let O := (samplingShapeOrdinal m n d).prod (FiniteOrdinal.fin capacity)
  exact List.mem_ofFn.mpr ⟨O.index (s, row), O.index.symm_apply_apply (s, row)⟩

/-- Empty and denominator-zero rows contribute false to an existential fold and true to a universal
fold. -/
def samplingRecoveredTruthFold (q : RealQuantifier)
    (read : SamplingShape m n d → ℕ → Bool) (capacity : ℕ)
    (truth : (Fin m → SignType) → Bool) : Bool :=
  let slots := samplingRecoveredSlots m n d capacity
  let usable := fun s : SamplingShape m n d × Fin capacity =>
    samplingRecoveredRowUsable m n d (read s.1) s.2.val
  let value := fun s : SamplingShape m n d × Fin capacity =>
    truth (samplingRecoveredInputProfile m n d (read s.1) s.2.val)
  match q with
  | .exists' => slots.any (fun s => usable s && value s)
  | .forall' => slots.all (fun s => !usable s || value s)

/-- The fold is true exactly when some usable row satisfies the predicate in existential mode or
every usable row does in universal mode. -/
theorem samplingRecoveredTruthFold_flags (q : RealQuantifier)
    (read : SamplingShape m n d → ℕ → Bool) (capacity : ℕ)
    (truth : (Fin m → SignType) → Bool) :
    samplingRecoveredTruthFold q read capacity truth = true ↔ match q with
    | .exists' => ∃ (s : SamplingShape m n d) (row : Fin capacity),
        samplingRecoveredRowUsable m n d (read s) row.val = true ∧
          truth (samplingRecoveredInputProfile m n d (read s) row.val) = true
    | .forall' => ∀ (s : SamplingShape m n d) (row : Fin capacity),
        samplingRecoveredRowUsable m n d (read s) row.val = true →
          truth (samplingRecoveredInputProfile m n d (read s) row.val) = true := by
  cases q with
  | exists' =>
    simp only [samplingRecoveredTruthFold, List.any_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨s, row⟩, _, ht⟩
      exact ⟨s, row, ht⟩
    · rintro ⟨s, row, ht⟩
      exact ⟨(s, row), mem_samplingRecoveredSlots s row, ht⟩
  | forall' =>
    simp only [samplingRecoveredTruthFold, List.all_eq_true]
    constructor
    · intro h s row hu
      have ht := h (s, row) (mem_samplingRecoveredSlots s row)
      change (!samplingRecoveredRowUsable m n d (read s) row.val ||
        truth (samplingRecoveredInputProfile m n d (read s) row.val)) = true at ht
      simpa only [hu, Bool.not_true, Bool.false_or] using ht
    · rintro h ⟨s, row⟩ _
      change (!samplingRecoveredRowUsable m n d (read s) row.val ||
        truth (samplingRecoveredInputProfile m n d (read s) row.val)) = true
      cases hu : samplingRecoveredRowUsable m n d (read s) row.val
      · rfl
      · exact h s row hu

/-- Each recovered usable row names a genuine usable chart root and records the input signs at its
sample point. -/
theorem samplingRecoveredUsable_sound (g : Fin m → MvPolynomial (Fin n) ℝ)
    (he : Even d) (hG : ∀ i, (g i).totalDegree ≤ d)
    (s : SamplingShape m n d) (read : ℕ → Bool) (h : SamplingRecoveredRows g s capacity read)
    (row : Fin capacity) (hu : samplingRecoveredRowUsable m n d read row.val = true) :
    ∃ r : UsableChartRoot g d, samplingRecoveredRowName s read row.val = r.name g ∧
      samplingRecoveredInputProfile m n d read row.val =
        fun i => SignType.sign (aeval (r.point g) (g i)) := by
  classical
  have ha : samplingRecoveredRowActive m n d read row.val = true := by
    simp only [samplingRecoveredRowUsable, Bool.and_eq_true] at hu
    exact hu.1
  obtain ⟨x, hx⟩ := h.sound row ha
  have hd := (hx.usable_iff.mp hu).2
  let r : UsableChartRoot g d := ⟨s, ⟨x.val, by
    exact Finset.mem_filter.mpr ⟨x.property, hd⟩⟩⟩
  exact ⟨r, Prod.ext rfl (funext (hx.thom r)), funext (hx.input r he hG)⟩

/-- Each usable chart root has a recovered usable row with its name and its input sign profile. -/
theorem samplingRecoveredUsable_complete (g : Fin m → MvPolynomial (Fin n) ℝ)
    (he : Even d) (hG : ∀ i, (g i).totalDegree ≤ d)
    (read : SamplingShape m n d → ℕ → Bool)
    (h : ∀ s, SamplingRecoveredRows g s capacity (read s)) (r : UsableChartRoot g d) :
    ∃ row : Fin capacity, samplingRecoveredRowUsable m n d (read r.1) row.val = true ∧
      samplingRecoveredRowName r.1 (read r.1) row.val = r.name g ∧ samplingRecoveredInputProfile m n
        d (read r.1) row.val =
        fun i => SignType.sign (aeval (r.point g) (g i)) := by
  classical
  have hr : r.2.val ∈ (sampleParameterPolynomial g r.1).roots.toFinset ∧
      (sampleChartCoordinates g r.1 none).eval r.2.val ≠ 0 := by
    simpa only [samplingChartRoots, Finset.mem_filter] using r.2.property
  obtain ⟨row, ha, hflags⟩ := (h r.1).complete ⟨r.2.val, hr.1⟩
  exact ⟨row, hflags.usable_iff.mpr ⟨ha, hr.2⟩,
    Prod.ext rfl (funext (hflags.thom r)), funext (hflags.input r he hG)⟩

/-- The physical fold is exact for every realized root table, including tables with duplicates. -/
theorem samplingTruthFold_iff_usableRoots (g : Fin m → MvPolynomial (Fin n) ℝ)
    (he : Even d) (hG : ∀ i, (g i).totalDegree ≤ d)
    (q : RealQuantifier) (read : SamplingShape m n d → ℕ → Bool)
    (h : ∀ s, SamplingRecoveredRows g s capacity (read s))
    (truth : (Fin m → SignType) → Bool) :
    samplingRecoveredTruthFold q read capacity truth = true ↔ match q with
    | .exists' => ∃ r : UsableChartRoot g d, truth (fun i => SignType.sign (aeval (r.point g)
      (g i))) = true
    | .forall' => ∀ r : UsableChartRoot g d, truth (fun i => SignType.sign (aeval (r.point g)
      (g i))) = true := by
  rw [samplingRecoveredTruthFold_flags]
  cases q with
  | exists' =>
    constructor
    · rintro ⟨s, row, hu, hv⟩
      obtain ⟨r, _, hEq⟩ := samplingRecoveredUsable_sound g he hG s (read s) (h s) row hu
      exact ⟨r, hEq ▸ hv⟩
    · rintro ⟨r, hr⟩
      obtain ⟨row, hu, _, hEq⟩ := samplingRecoveredUsable_complete g he hG read h r
      exact ⟨r.1, row, hu, hEq.symm ▸ hr⟩
  | forall' =>
    constructor
    · intro hf r
      obtain ⟨row, hu, _, hEq⟩ := samplingRecoveredUsable_complete g he hG read h r
      exact hEq ▸ hf r.1 row hu
    · intro hr s row hu
      obtain ⟨r, _, hEq⟩ := samplingRecoveredUsable_sound g he hG s (read s) (h s) row hu
      exact hEq.symm ▸ hr r

end RelativizedClasses
