import SchubertSandwich.CompactIncidence.PolarEvaluationFibers
import SchubertSandwich.CompactIncidence.SchubertJetPeriodicity
import SchubertSandwich.CompactIncidence.SchubertWBounds
import SchubertSandwich.CompactIncidence.WordMatricesSpec

/-! # Formulas and dimensions for the polar incidence construction -/

noncomputable section

namespace CompactIncidence

open FlagVarieties SchubertIntersections Schubert.FinPermutation Set MeasureTheory
open scoped Matrix.Norms.Frobenius

/-- A flag in the incidence fiber is exactly the corresponding common flag in the
three translated Schubert varieties. -/
theorem incidenceSpace_spec {n : ℕ} (u v w : Equiv.Perm (Fin n)) (G : UnitaryPair n) :
    (∀ q : SchubertIncidenceSpace u v w, (q.val.1, q.val.2) =
      (incidenceTarget q, incidenceFlag q)) ∧
    ∃ e : {q : SchubertIncidenceSpace u v w // incidenceTarget q = G} ≃
        unitarySchubertIntersection u v w G,
      ∀ q, (e q).val = incidenceFlag q.val :=
  ⟨fun _ => rfl, incidenceTargetFiberEquiv u v w G, fun _ => rfl⟩

/-- Right multiplication preserves Haar measure, and every proper algebraic
subset of invertible pairs restricts to a Haar-null unitary locus. -/
theorem unitaryZariskiGeneral_spec {n : ℕ} (hn : 0 < n)
    (Q : Set (MvPolynomial ((Fin n × Fin n) ⊕ (Fin n × Fin n)) ℂ))
    (hQ : matrixPairZariskiLocus Q ≠ univ) (g : UnitaryPair n) :
    (∀ᵐ G : UnitaryPair n ∂unitaryPairHaar n,
      (Unitary.toUnits G.1, Unitary.toUnits G.2) ∉ matrixPairZariskiLocus Q) ∧
    MeasurePreserving (fun G : UnitaryPair n => G * g) (unitaryPairHaar n) (unitaryPairHaar n) := by
  refine ⟨?_, measurePreserving_mul_right _ g⟩
  rw [ae_iff]
  simpa only [not_not] using measure_unitaryPair_zariskiLocus hn (unitaryPairHaar n) Q hQ

/-- The three reduced word lengths give the radial dimension. The interior
restricts those coordinates alone and a frame change is a diagonal unitary. -/
theorem polarParametrization_spec {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) :
    let words := schubertWords u v w
    words.size = length (u.trans Fin.revPerm) + length (v.trans Fin.revPerm) + length w ∧
      words.size = n * (n - 1) ∧ words.dimension = 2 * (n * n) ∧
      (∀ ω : PolarParameterSpace words, ω ∈ polarParameterInterior words ↔
        ∀ i, 0 < (ω.1 i : ℝ) ∧ (ω.1 i : ℝ) < 1) ∧
      ∀ U V : Matrix.unitaryGroup (Fin n) ℂ, unitaryFlag U = unitaryFlag V ↔
        ∃ D : diagonalUnitarySubgroup (Fin n) ℂ, U * (D : Matrix.unitaryGroup (Fin n) ℂ) = V := by
  dsimp only
  refine ⟨?_, ?_, schubertWords_dimension u v w hb, fun _ => Iff.rfl, ?_⟩
  · simp only [IncidenceWords.size, schubertWords, canonicalReducedWord_length, Nat.add_assoc]
  · exact schubertWords_size u v w hb
  · intro U V
    constructor
    · intro h
      exact (existsUnique_diagonal_frame U V h).exists
    · rintro ⟨D, rfl⟩
      exact (unitaryFlag_eq_iff _ _).mpr (by simpa only [inv_mul_cancel_left] using D.property)

/-- The pair and flag coordinates of the polar parametrization have precisely the
ordered unitary-word, phase and fixed-frame form. -/
theorem incidencePar_display {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (ω : PolarParameterSpace (schubertWords u v w)) :
    let words := schubertWords u v w
    let z : Fin words.size → ℂ := fun i => (ω.1 i : ℝ) * unitPhase (normalizedAngle (ω.2.1 i))
    let V₁ := diskWord words.first.get (fun i => z (occurrenceIndexEquiv words (.inl i)))
    let V₂ := diskWord words.second.get (fun i => z (occurrenceIndexEquiv words (.inr (.inl i))))
    let V₃ := diskWord words.third.get (fun i => z (occurrenceIndexEquiv words (.inr (.inr i))))
    let D₂ := Matrix.diagonal (fun i => unitPhase (normalizedAngle (ω.2.2.1 i)))
    let D₃ := Matrix.diagonal (fun i => unitPhase (normalizedAngle (ω.2.2.2 i)))
    let q := incidencePar u v w ω
    ((incidenceTarget q).1.val, (incidenceTarget q).2.val) =
      (incidenceRho u * V₁ * D₂ * star V₂, incidenceRho u * V₁ * D₃ * star V₃) ∧
    incidenceFlag q = flagTransport n (Unitary.toUnits (schubertFirstFrame u),
      diskWordFlag words.first.get (fun i => z (occurrenceIndexEquiv words (.inl i)))) := by
  let words := schubertWords u v w
  let x := normalizedPolarLift words ω
  change incidenceMap (incidenceRho u) words x = _ ∧
    incidenceSourceFlag (schubertFirstFrame u) words x = _
  rw [incidenceMap_sourceDisks]
  simp only [incidenceSourceFlag, sourceDisks, x, normalizedPolarLift, Equiv.symm_apply_apply,
    phaseDiagonal, frameIncidence, words, and_self]

/-- Evaluation is the composition with the incidence projection, and the radial
boundary is the union of the two endpoint faces for each radius. -/
theorem evSchub_composition_spec {n : ℕ} (u v w : Equiv.Perm (Fin n)) :
    evSchub u v w = incidenceTarget ∘ incidencePar u v w ∧
    ∀ ω : PolarParameterSpace (schubertWords u v w),
      ω ∈ (polarParameterInterior (schubertWords u v w))ᶜ ↔
        ∃ i, (ω.1 i : ℝ) = 0 ∨ (ω.1 i : ℝ) = 1 := by
  refine ⟨rfl, ?_⟩
  intro ω
  change (¬ ∀ i, 0 < (ω.1 i : ℝ) ∧ (ω.1 i : ℝ) < 1) ↔ _
  rw [not_forall]
  apply exists_congr
  intro i
  have h := (ω.1 i).property
  rw [not_and_or, not_lt, not_lt]
  exact or_congr ⟨fun h₀ => le_antisymm h₀ h.1, le_of_eq⟩
    ⟨fun h₁ => le_antisymm h.2 h₁, fun ht => ht.ge⟩

/-- Polar boundary and critical values are Haar-null. -/
theorem evSchubBoundaryCritical_spec {n : ℕ} (hn : 0 < n) (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) :
    unitaryPairHaar n (evSchub u v w '' (polarParameterInterior (schubertWords u v w))ᶜ) = 0 ∧
      unitaryPairHaar n (schubertUnitaryCriticalValues u v w hb) = 0 :=
  ⟨measure_evSchub_boundary hn u v w hb _, measure_schubertUnitaryCriticalValues hn u v w hb _⟩

/-- Hermitian coordinates start with the diagonal and then the lower entries'
paired real and imaginary parts in row order. -/
theorem hermitianCoordinates_spec (n : ℕ) :
    (∀ U : Matrix (Fin n) (Fin n) ℂ,
      imaginaryHermitian U = (2 * Complex.I)⁻¹ • (U - star U)) ∧
    (∀ i : Fin n, (hermitianIndexEquiv n (i, i)).val = i.val) ∧
    ∀ (H : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n), j < i →
      (hermitianIndexEquiv n (i, j)).val = n + i.val * (i.val - 1) + 2 * j.val ∧
      (hermitianIndexEquiv n (j, i)).val = n + i.val * (i.val - 1) + 2 * j.val + 1 ∧
      hermitianCoords H i j = (H i j).re ∧ hermitianCoords H j i = (H i j).im := by
  refine ⟨imaginaryHermitian_eq_smul, fun i => ?_, ?_⟩
  · rw [hermitianIndexEquiv_val]
    simp [hermitianCoordinateNumber]
  · intro H i j h
    have h₁ : j.val < i.val := h
    have h₂ : j ≠ i := ne_of_lt h
    have h₃ : i ≠ j := ne_of_gt h
    simp [hermitianIndexEquiv_val, hermitianCoordinateNumber, hermitianCoords,
      h, h₁, h₂, h₃, ne_of_lt h₁, ne_of_gt h₁, not_lt_of_ge h.le, not_lt_of_ge h₁.le]

/-- The real evaluation and nonnegative identity distance come from the
Hermitian projection and the squared product Frobenius norm. -/
theorem evImDistISq_spec {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (ω : PolarParameterSpace (schubertWords u v w)) :
    let G := evSchub u v w ω
    evIm u v w ω = targetCoords (G.1.val, G.2.val) ∧
      distISq u v w ω = ‖G.1.val - 1‖ ^ 2 + ‖G.2.val - 1‖ ^ 2 ∧
      0 ≤ distISq u v w ω := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [distISq, squaredIdentityDistance_eq_norm_sq]
  · exact add_nonneg (squaredIdentityDistance_nonneg _) (squaredIdentityDistance_nonneg _)

/-- The six derivative operator bounds in Euclidean source coordinates. For
the unitary matrix pair the target norm is the product Frobenius norm. -/
theorem compactDerivativeBounds_spec {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (x a b : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    let K : ℝ := 10 ^ 6 * (((2 * (n * n) : ℕ) : ℝ) ^ 2)
    let D := fderiv ℝ (schubertEuclideanIncidence u v w hb) x a
    let D₂ := fderiv ℝ (fderiv ℝ (schubertEuclideanIncidence u v w hb)) x a b
    Real.sqrt (‖D.1‖ ^ 2 + ‖D.2‖ ^ 2) ≤ K * ‖a‖ ∧
    Real.sqrt (‖D₂.1‖ ^ 2 + ‖D₂.2‖ ^ 2) ≤ K * ‖a‖ * ‖b‖ ∧
    ‖fderiv ℝ (schubertEuclideanCoords u v w hb) x‖ ≤ K ∧
    ‖fderiv ℝ (fderiv ℝ (schubertEuclideanCoords u v w hb)) x‖ ≤ K ∧
    ‖fderiv ℝ (schubertEuclideanMarker u v w hb) x‖ ≤ K ∧
    ‖fderiv ℝ (fderiv ℝ (schubertEuclideanMarker u v w hb)) x‖ ≤ K := by
  simpa only [coe_euclideanBound] using schubertEuclidean_common_bounds u v w hb x a b

end CompactIncidence
