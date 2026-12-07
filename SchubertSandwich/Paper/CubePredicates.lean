import SchubertSandwich.Paper.DyadicCubeSets
import SchubertSandwich.CubeCovers.Taylor
import SchubertSandwich.LinearProgramming.Matrix.RowReductionBounds

/-! # The common-witness predicates

Each witness has a source cube and a guarded coefficient slot. Upper acceptance uses a
closed inverse-coordinate box or a closed box-slab. Lower acceptance adds conditioning
and strict inner membership to exactly the same witness.
-/

namespace Sandwich

open Set CubeCovers Matrix

/-- The conditioning test at the fixed concrete mesh sizes. -/
def cubeGood {n s : ℕ} (data : RationalAffineData (coordinateDimension n)) : Prop :=
  dyadicCubeGood (sourcePrecision n s) data

/-- Retain a cube exactly when its rational marker approximation is at most one. -/
def cubeRetained {d : ℕ} (data : RationalAffineData d) : Prop := data.marker ≤ 1

/-- The canonical affine error radius used by both predicates. -/
noncomputable def cubeError (n s : ℕ) : ℝ :=
  (coverBound n : ℝ) * (sourceMesh n s : ℝ) ^ 2 / 4

/-- The closed rational affine outer enclosure for one cube. -/
noncomputable def cubeOuter {n s : ℕ} (data : RationalAffineData (coordinateDimension n)) :
    Set (Fin (coordinateDimension n) → ℝ) := dyadicCubeOuter (sourcePrecision n s) data

/-- A singular cube has empty core; a nonsingular cube uses its inverse equivalence. -/
noncomputable def cubeInner {n s : ℕ} (data : RationalAffineData (coordinateDimension n)) :
    Set (Fin (coordinateDimension n) → ℝ) := dyadicCubeInner (sourcePrecision n s) data

/-- The dyadic outer test at the selected lengths. -/
theorem cubeOuter_eq {n s : ℕ} (data : RationalAffineData (coordinateDimension n)) :
    cubeOuter (s := s) data = by
      classical
      exact if hgood : cubeGood (s := s) data then
        inverseBox data.realValue (data.realEquiv hgood.1)
          ((sourceMesh n s : ℝ) / 2) (cubeError n s)
      else
        let normal := fun i => (LinearProgramming.slabNormal data.linear i : ℝ)
        slabBox data.realValue normal
          (((coverBound n : ℝ) + 1) * ((sourceMesh n s : ℝ) / 2) + cubeError n s)
          (((sourceMesh n s : ℝ) / 2) * rowOneNorm (normal ᵥ* data.linear.map (algebraMap ℚ ℝ)) +
            cubeError n s * rowOneNorm normal) := rfl

/-- The dyadic inner test at the selected lengths. -/
theorem cubeInner_eq {n s : ℕ} (data : RationalAffineData (coordinateDimension n)) :
    cubeInner (s := s) data = if hdet : data.linear.det ≠ 0 then
      innerSet data.realValue (data.realEquiv hdet) ((sourceMesh n s : ℝ) / 2) (cubeError n s)
    else ∅ := rfl

/-- The exact rational retention comparison agrees with its real interpretation. -/
theorem cubeRetained_iff_real {d : ℕ} (data : RationalAffineData d) :
    cubeRetained data ↔ (data.marker : ℝ) ≤ 1 := by
  constructor <;> intro h
  · exact_mod_cast h
  · exact_mod_cast h

/-- On a good cube, outer membership uses the rational inverse norm. -/
theorem mem_cubeOuter_iff_of_good {n s : ℕ}
    (data : RationalAffineData (coordinateDimension n)) (hgood : cubeGood (s := s) data)
    (t : Fin (coordinateDimension n) → ℝ) :
    t ∈ cubeOuter (s := s) data ↔
      ‖data.realInverse (t - data.realValue)‖ ≤
        (sourceMesh n s : ℝ) / 2 + (data.inverseNorm : ℝ) * cubeError n s := by
  classical
  rw [cubeOuter_eq, dite_eq_left hgood, mem_inverseBox]
  change ‖(data.realEquiv hgood.1).symm.toContinuousLinearMap (t - data.realValue)‖ ≤
      (sourceMesh n s : ℝ) / 2 +
        ‖(data.realEquiv hgood.1).symm.toContinuousLinearMap‖ * cubeError n s ↔ _
  rw [data.realEquiv_symm_toContinuousLinearMap, ← data.cast_inverseNorm]

/-- On a bad cube, outer membership is exactly the box and computed-normal slab comparison. -/
theorem mem_cubeOuter_iff_of_bad {n s : ℕ}
    (data : RationalAffineData (coordinateDimension n)) (hbad : ¬cubeGood (s := s) data)
    (t : Fin (coordinateDimension n) → ℝ) :
    t ∈ cubeOuter (s := s) data ↔
      let normal := fun i => (LinearProgramming.slabNormal data.linear i : ℝ)
      ‖t - data.realValue‖ ≤
          (((coverBound n : ℝ) + 1) * ((sourceMesh n s : ℝ) / 2) + cubeError n s) ∧
        |normal ⬝ᵥ (t - data.realValue)| ≤
          ((sourceMesh n s : ℝ) / 2) *
            rowOneNorm (normal ᵥ* data.linear.map (algebraMap ℚ ℝ)) +
              cubeError n s * rowOneNorm normal := by
  classical
  rw [cubeOuter_eq, dite_eq_right hbad]
  rfl

/-- The real interpretation of the computed rational normal has supremum norm one. -/
theorem norm_slabNormal_cast {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (hd : 0 < d) :
    ‖fun i => (LinearProgramming.slabNormal A i : ℝ)‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro i
    rw [Real.norm_eq_abs]
    exact_mod_cast LinearProgramming.abs_slabNormal_le_one A hd i
  · obtain ⟨i, hi⟩ := LinearProgramming.exists_abs_slabNormal_eq_one A hd
    have hiR : |(LinearProgramming.slabNormal A i : ℝ)| = 1 := by exact_mod_cast hi
    have h := norm_le_pi_norm (fun j => (LinearProgramming.slabNormal A j : ℝ)) i
    simpa only [Real.norm_eq_abs, hiR] using h

/-- Failed rational conditioning gives the real action bound for the computed normal. -/
theorem slabNormal_cast_row_bound {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ)
    (hd : 0 < d) (σ : ℚ) (hσ : 0 ≤ σ)
    (hbad : A.det = 0 ∨ ¬∀ i, (∑ j, |A⁻¹ i j|) * σ ≤ 1 / 4) :
    rowOneNorm ((fun i => (LinearProgramming.slabNormal A i : ℝ)) ᵥ*
      A.map (algebraMap ℚ ℝ)) ≤ 4 * d * (σ : ℝ) := by
  rw [rowOneNorm_vecMul_ratCast]
  exact_mod_cast LinearProgramming.slabNormal_bad_row_bound A hd σ hσ hbad

/-- The upper acceptance event for exactly one cube-slot witness. -/
def upperEvent {n s : ℕ} (coeffs : SourceIndex n s → RationalAffineData (coordinateDimension n))
    (witness : CoverWitness n s) : Set (Fin (coordinateDimension n) → ℝ) :=
  {t | cubeRetained (coeffs witness.1) ∧ t ∈ cubeOuter (s := s) (coeffs witness.1) ∧
    (¬cubeGood (s := s) (coeffs witness.1) ∨ witness.2.val = 0)}

/-- The lower event is the upper event with conditioning and strict inner membership. -/
def lowerEvent {n s : ℕ} (coeffs : SourceIndex n s → RationalAffineData (coordinateDimension n))
    (witness : CoverWitness n s) : Set (Fin (coordinateDimension n) → ℝ) :=
  {t | t ∈ upperEvent coeffs witness ∧ cubeGood (s := s) (coeffs witness.1) ∧
    t ∈ cubeInner (s := s) (coeffs witness.1)}

/-- Both predicates use the same witness, so lower acceptance always implies upper acceptance. -/
theorem lowerEvent_subset_upperEvent {n s : ℕ}
    (coeffs : SourceIndex n s → RationalAffineData (coordinateDimension n))
    (witness : CoverWitness n s) : lowerEvent coeffs witness ⊆ upperEvent coeffs witness :=
  fun _ ht => ht.1

/-- The finite upper witness set at a fixed real target. -/
noncomputable def upperWitnesses {n s : ℕ}
    (coeffs : SourceIndex n s → RationalAffineData (coordinateDimension n))
    (t : Fin (coordinateDimension n) → ℝ) : Finset (CoverWitness n s) := by
  classical
  exact Finset.univ.filter fun witness => t ∈ upperEvent coeffs witness

/-- The finite lower witness set at the same target, with the same witness type. -/
noncomputable def lowerWitnesses {n s : ℕ}
    (coeffs : SourceIndex n s → RationalAffineData (coordinateDimension n))
    (t : Fin (coordinateDimension n) → ℝ) : Finset (CoverWitness n s) := by
  classical
  exact Finset.univ.filter fun witness => t ∈ lowerEvent coeffs witness

/-- Membership of an upper witness is exactly its event test. -/
@[simp] theorem mem_upperWitnesses {n s : ℕ}
    (coeffs : SourceIndex n s → RationalAffineData (coordinateDimension n))
    (t : Fin (coordinateDimension n) → ℝ) (witness : CoverWitness n s) :
    witness ∈ upperWitnesses coeffs t ↔ t ∈ upperEvent coeffs witness := by
  classical
  simp only [upperWitnesses, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Membership of a lower witness is exactly its event test. -/
@[simp] theorem mem_lowerWitnesses {n s : ℕ}
    (coeffs : SourceIndex n s → RationalAffineData (coordinateDimension n))
    (t : Fin (coordinateDimension n) → ℝ) (witness : CoverWitness n s) :
    witness ∈ lowerWitnesses coeffs t ↔ t ∈ lowerEvent coeffs witness := by
  classical
  simp only [lowerWitnesses, Finset.mem_filter, Finset.mem_univ, true_and]

end Sandwich
