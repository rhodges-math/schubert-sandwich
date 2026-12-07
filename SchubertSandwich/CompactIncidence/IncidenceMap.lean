import SchubertSandwich.CompactIncidence.DiskWord
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Push
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi

/-! # Polar products and the compact incidence map

The source lists all radii, then all rotation angles, then the two terminal diagonal
angle vectors. Products are in increasing word order, with the adjoint on the right.
-/

noncomputable section

namespace CompactIncidence

open scoped Classical

/-- Three adjacent-label words used by the three flag factors. -/
structure IncidenceWords (n : ℕ) where
  /-- Adjacent rotation labels for the shared left flag factor. -/
  first : List (Fin (n - 1))
  /-- Adjacent rotation labels for the right flag factor of the first component. -/
  second : List (Fin (n - 1))
  /-- Adjacent rotation labels for the right flag factor of the second component. -/
  third : List (Fin (n - 1))

/-- The total number of rotation occurrences in the three words. -/
def IncidenceWords.size {n : ℕ} (words : IncidenceWords n) : ℕ :=
  words.first.length + (words.second.length + words.third.length)

/-- The number of radii, rotation angles and two terminal phase vectors. -/
def IncidenceWords.dimension {n : ℕ} (words : IncidenceWords n) : ℕ :=
  words.size + (words.size + (n + n))

/-- A full-turn phase in a real angular coordinate. -/
def unitPhase (θ : ℝ) : ℂ := Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)

/-- The real part of a full-turn phase is its cosine. -/
theorem unitPhase_re (θ : ℝ) : (unitPhase θ).re = Real.cos (2 * Real.pi * θ) := by
  simp [unitPhase, Complex.exp_re]

/-- The imaginary part of a full-turn phase is its sine. -/
theorem unitPhase_im (θ : ℝ) : (unitPhase θ).im = Real.sin (2 * Real.pi * θ) := by
  simp [unitPhase, Complex.exp_im]

/-- Every full-turn phase has complex norm one. -/
theorem norm_unitPhase (θ : ℝ) : ‖unitPhase θ‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

/-- A phase multiplied by its conjugate is one. -/
theorem unitPhase_mul_star (θ : ℝ) : unitPhase θ * star (unitPhase θ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_unitPhase]
  norm_num

/-- Increasing a full-turn angle by one leaves its phase unchanged. -/
theorem unitPhase_add_one (θ : ℝ) : unitPhase (θ + 1) = unitPhase θ := by
  have hangle : ((2 * Real.pi * (θ + 1) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I + 2 * (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  unfold unitPhase
  rw [hangle]
  exact Complex.exp_periodic _

/-- Every integral full turn leaves the unit phase unchanged. -/
theorem unitPhase_add_int (θ : ℝ) (m : ℤ) : unitPhase (θ + m) = unitPhase θ := by
  have hperiod : Function.Periodic unitPhase 1 := unitPhase_add_one
  simpa only [mul_one] using hperiod.int_mul m θ

/-- The terminal unitary diagonal matrix specified by its full-turn angles. -/
def phaseDiagonal {n : ℕ} (θ : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => unitPhase (θ i))

/-- The individual independent phase factors multiply to the full terminal diagonal. -/
theorem phaseDiagonal_ofFn_prod {n : ℕ} (θ : Fin n → ℝ) :
    (List.ofFn fun i : Fin n => phaseDiagonal (Pi.single i (θ i))).prod =
      phaseDiagonal θ := by
  let phases : List (Fin n → ℂ) :=
    List.ofFn fun i : Fin n => fun j => unitPhase ((Pi.single i (θ i) : Fin n → ℝ) j)
  have hlist : (List.ofFn fun i : Fin n => phaseDiagonal (Pi.single i (θ i))) =
      phases.map (Matrix.diagonalRingHom (Fin n) ℂ) := by
    rw [List.map_ofFn]
    rfl
  rw [hlist, ← map_list_prod]
  apply congrArg Matrix.diagonal
  funext j
  rw [Pi.list_prod_apply, List.map_ofFn, List.prod_ofFn]
  rw [Finset.prod_eq_single j]
  · simp only [Function.comp_apply, Pi.single_eq_same]
  · intro i _ hij
    simp [Pi.single_apply, Ne.symm hij, unitPhase]
  · simp

/-- Reversing the independent phase factors gives the same terminal diagonal. -/
theorem phaseDiagonal_reverse_ofFn_prod {n : ℕ} (θ : Fin n → ℝ) :
    (List.ofFn fun i : Fin n => phaseDiagonal (Pi.single i (θ i))).reverse.prod =
      phaseDiagonal θ := by
  let phases : List (Fin n → ℂ) :=
    List.ofFn fun i : Fin n => fun j => unitPhase ((Pi.single i (θ i) : Fin n → ℝ) j)
  have hlist : (List.ofFn fun i : Fin n => phaseDiagonal (Pi.single i (θ i))) =
      phases.map (Matrix.diagonalRingHom (Fin n) ℂ) := by
    rw [List.map_ofFn]
    rfl
  calc
    _ = (phases.reverse.map (Matrix.diagonalRingHom (Fin n) ℂ)).prod := by
      rw [hlist, List.map_reverse]
    _ = Matrix.diagonalRingHom (Fin n) ℂ phases.prod := by
      rw [← map_list_prod, List.prod_reverse]
    _ = (List.ofFn fun i : Fin n => phaseDiagonal (Pi.single i (θ i))).prod := by
      rw [hlist, ← map_list_prod]
    _ = phaseDiagonal θ := phaseDiagonal_ofFn_prod θ

/-- Every terminal phase diagonal is unitary. -/
theorem phaseDiagonal_mem_unitaryGroup {n : ℕ} (θ : Fin n → ℝ) :
    phaseDiagonal θ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [phaseDiagonal, Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply]
    exact unitPhase_mul_star (θ i)
  · simp [phaseDiagonal, Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply,
      hij, (Ne.symm hij)]

/-- A word evaluated in polar radius and angle coordinates. -/
def polarDiskWord {n : ℕ} (word : List (Fin (n - 1)))
    (r θ : Fin word.length → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  diskWord word.get (fun i => (r i : ℂ) * unitPhase (θ i))

/-- Every polar word is unitary for all real radii and angles. -/
theorem polarDiskWord_mem_unitaryGroup {n : ℕ} (word : List (Fin (n - 1)))
    (r θ : Fin word.length → ℝ) :
    polarDiskWord word r θ ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  diskWord_mem_unitaryGroup _ _

/-- The ordered two-target incidence expression in three unitary frames and two phases. -/
def frameIncidence {n : ℕ} (ρ V₁ V₂ V₃ D₂ D₃ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  (ρ * V₁ * D₂ * star V₂, ρ * V₁ * D₃ * star V₃)

/-- Unitary frame and phase factors give two unitary incidence targets. -/
theorem frameIncidence_mem_unitaryGroup {n : ℕ}
    {ρ V₁ V₂ V₃ D₂ D₃ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (h₁ : V₁ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (h₂ : V₂ ∈ Matrix.unitaryGroup (Fin n) ℂ) (h₃ : V₃ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hD₂ : D₂ ∈ Matrix.unitaryGroup (Fin n) ℂ) (hD₃ : D₃ ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (frameIncidence ρ V₁ V₂ V₃ D₂ D₃).1 ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      (frameIncidence ρ V₁ V₂ V₃ D₂ D₃).2 ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  exact ⟨Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hρ h₁) hD₂)
      (Unitary.star_mem h₂),
    Submonoid.mul_mem _ (Submonoid.mul_mem _ (Submonoid.mul_mem _ hρ h₁) hD₃)
      (Unitary.star_mem h₃)⟩

/-- The three occurrence lists occupy consecutive blocks of the rotation coordinates. -/
def occurrenceIndexEquiv {n : ℕ} (words : IncidenceWords n) :
    Fin words.first.length ⊕ (Fin words.second.length ⊕ Fin words.third.length) ≃
      Fin words.size :=
  ((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv

/-- Radii, rotation angles, and the two diagonal angle blocks in source order. -/
def sourceIndexEquiv {n : ℕ} (words : IncidenceWords n) :
    Fin words.size ⊕ (Fin words.size ⊕ (Fin n ⊕ Fin n)) ≃ Fin words.dimension :=
  ((Equiv.refl _).sumCongr
    (((Equiv.refl _).sumCongr finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

/-- Membership in the radius block is exactly the natural prefix test. -/
theorem sourceIndexEquiv_radial_iff {n : ℕ} (words : IncidenceWords n)
    (k : Fin words.dimension) :
    (∃ i : Fin words.size, sourceIndexEquiv words (.inl i) = k) ↔ k.val < words.size := by
  constructor
  · rintro ⟨i, rfl⟩
    exact i.isLt
  · intro hk
    refine ⟨⟨k.val, hk⟩, ?_⟩
    apply Fin.ext
    rfl

/-- The polar incidence map with phases between the word factors, retaining every central phase. -/
def incidenceMap {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  let r : Fin words.size → ℝ := fun i => x (sourceIndexEquiv words (Sum.inl i))
  let θ : Fin words.size → ℝ := fun i => x (sourceIndexEquiv words (Sum.inr (Sum.inl i)))
  let φ₂ : Fin n → ℝ := fun i => x (sourceIndexEquiv words (Sum.inr (Sum.inr (Sum.inl i))))
  let φ₃ : Fin n → ℝ := fun i => x (sourceIndexEquiv words (Sum.inr (Sum.inr (Sum.inr i))))
  let e := occurrenceIndexEquiv words
  frameIncidence ρ
    (polarDiskWord words.first (fun i => r (e (Sum.inl i))) (fun i => θ (e (Sum.inl i))))
    (polarDiskWord words.second (fun i => r (e (Sum.inr (Sum.inl i))))
      (fun i => θ (e (Sum.inr (Sum.inl i)))))
    (polarDiskWord words.third (fun i => r (e (Sum.inr (Sum.inr i))))
      (fun i => θ (e (Sum.inr (Sum.inr i)))))
    (phaseDiagonal φ₂) (phaseDiagonal φ₃)

/-- All angular coordinates, including both terminal central phases, have
independent integer periods in the global real source lift. -/
theorem incidenceMap_add_integer_angles {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ)
    (words : IncidenceWords n) (x : Fin words.dimension → ℝ)
    (m : Fin words.dimension → ℤ)
    (hr : ∀ i, m (sourceIndexEquiv words (Sum.inl i)) = 0) :
    incidenceMap ρ words (fun i => x i + m i) = incidenceMap ρ words x := by
  simp only [incidenceMap, polarDiskWord, phaseDiagonal, hr, Int.cast_zero,
    add_zero, unitPhase_add_int]

/-- The polar incidence map has unitary targets at every real source point. -/
theorem incidenceMap_mem_unitaryGroup {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ ∈ Matrix.unitaryGroup (Fin n) ℂ) (words : IncidenceWords n)
    (x : Fin words.dimension → ℝ) :
    (incidenceMap ρ words x).1 ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      (incidenceMap ρ words x).2 ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  exact frameIncidence_mem_unitaryGroup hρ
    (polarDiskWord_mem_unitaryGroup _ _ _) (polarDiskWord_mem_unitaryGroup _ _ _)
    (polarDiskWord_mem_unitaryGroup _ _ _) (phaseDiagonal_mem_unitaryGroup _)
    (phaseDiagonal_mem_unitaryGroup _)

end CompactIncidence
