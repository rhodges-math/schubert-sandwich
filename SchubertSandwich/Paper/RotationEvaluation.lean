import SchubertSandwich.DyadicEvaluation.Rotations.FactorJetBounds
import SchubertSandwich.DyadicEvaluation.Rotations.FactorLoopFP
import SchubertSandwich.DyadicEvaluation.Rotations.FactorLoopError
import SchubertSandwich.CompactIncidence.PolarFactors
import SchubertSandwich.CompactIncidence.MatrixCoordinates
import SchubertSandwich.CompactIncidence.IncidenceMap

/-!
# Matching rational factor tables with the exact incidence factors

The evaluator's natural coordinate metadata selects the same finite source directions as the
exact compact incidence map. Canonical block entry formulas include the identity complement.
-/

noncomputable section

namespace Sandwich

open RationalRotations DyadicEvaluation CompactIncidence
open scoped Matrix.Norms.Frobenius

/-- The sparse polar tables approximate the exact block in finite source coordinate directions. -/
theorem globalPolarJet_source_error {d : ℕ} (imag : Bool) (radial angular : Fin d)
    (hab : radial ≠ angular) (x : Fin d → ℚ) (hθ : |(x angular : ℝ)| ≤ 1)
    (a : ℕ) (i j : Fin 2) :
    JetClose ((sparseJet (fun k : Fin d => some k.val)
      (globalPolarJet imag (x radial) (x angular) a radial.val angular.val i j)).map
        (fun q : ℚ => (q : ℝ)))
      (secondJet (fun k : Fin d => (Pi.single k 1 : Fin d → ℝ)) (fun y : Fin d → ℝ =>
        if imag then (polarRotation (y radial) (y angular) i j).im
        else (polarRotation (y radial) (y angular) i j).re) (fun k => (x k : ℝ)))
      ((1 / 2 : ℝ) ^ a) := by
  let entry : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ :=
    (if imag then Complex.imCLM else Complex.reCLM).comp (matrixEntryCLM i j)
  have hf : ContDiff ℝ 2 (fun y : ℝ × ℝ => entry (polarMap y)) :=
    entry.contDiff.comp (contDiff_polarMap 2)
  have hfun : (fun y : ℝ × ℝ => entry (polarMap y)) =
      fun y => if imag then (polarRotation y.1 y.2 i j).im
        else (polarRotation y.1 y.2 i j).re := by
    funext y
    cases imag <;> rfl
  have hsource := secondJet_sparse (E := ℝ × ℝ) (F := ℝ) (G := Fin d → ℝ)
    polarDirections (fun k : Fin d => (Pi.single k 1 : Fin d → ℝ))
    (coordinatePairCLM radial angular)
    (fun k : Fin d => polarDirectionLookup radial.val angular.val k.val)
    (fun k => by
      by_cases hk : k = radial
      · subst k
        simp [coordinatePairCLM_apply, polarDirectionLookup, polarDirections,
          polarRadialCoeff, polarAngularCoeff, Ne.symm hab]
      · by_cases hl : k = angular
        · subst k
          simp [coordinatePairCLM_apply, polarDirectionLookup, polarDirections,
            polarRadialCoeff, polarAngularCoeff, Fin.val_inj, hab, Ne.symm hab]
        · simp [coordinatePairCLM_apply, polarDirectionLookup, Fin.val_inj,
            hk, Ne.symm hk, hl, Ne.symm hl])
    (hf.differentiable (by norm_num))
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
    (fun k => (x k : ℝ))
  rw [hfun] at hsource
  have hfunSource :
      (fun y : Fin d → ℝ => entry (polarMap (coordinatePairCLM radial angular y))) =
      fun y => if imag then (polarRotation (y radial) (y angular) i j).im
        else (polarRotation (y radial) (y angular) i j).re := by
    funext y
    exact congrFun hfun (coordinatePairCLM radial angular y)
  rw [hfunSource] at hsource
  rw [hsource]
  rw [sparseJet_map _ (by simp only [Rat.cast_zero])]
  have h := sparseJet_close (fun k : Fin d => some k.val)
    (globalPolarJet_error imag (x radial) (x angular) hθ a radial.val angular.val i j)
  rw [coordinatePairCLM_apply]
  simpa only [sparseJet] using h

/-- The rational embedded entry tables approximate the canonical exact adjacent block. -/
theorem embeddedPolarComplexJet_source_error {n d : ℕ} (imag : Bool)
    (active : Fin (n - 1)) (radial angular : Fin d) (hab : radial ≠ angular)
    (x : Fin d → ℚ) (hθ : |(x angular : ℝ)| ≤ 1) (a : ℕ) (i j : Fin n) :
    JetClose ((sparseJet (fun k : Fin d => some k.val)
      (embeddedPolarComplexJet imag active.val radial.val angular.val
        (x radial) (x angular) a i.val j.val)).map (fun q : ℚ => (q : ℝ)))
      (secondJet (fun k : Fin d => (Pi.single k 1 : Fin d → ℝ)) (fun y : Fin d → ℝ =>
        if imag then (blockEmbed (adjacentEmbedding active)
          (polarRotation (y radial) (y angular)) i j).im
        else (blockEmbed (adjacentEmbedding active)
          (polarRotation (y radial) (y angular)) i j).re) (fun k => (x k : ℝ)))
      ((1 / 2 : ℝ) ^ a) := by
  by_cases hsupport : (i.val = active.val ∨ i.val = active.val + 1) ∧
      (j.val = active.val ∨ j.val = active.val + 1)
  · have hfun : (fun y : Fin d → ℝ =>
        if imag then (blockEmbed (adjacentEmbedding active)
          (polarRotation (y radial) (y angular)) i j).im
        else (blockEmbed (adjacentEmbedding active)
          (polarRotation (y radial) (y angular)) i j).re) =
        fun y => if imag then (polarRotation (y radial) (y angular)
          (polarLocalIndex active.val i.val) (polarLocalIndex active.val j.val)).im
        else (polarRotation (y radial) (y angular)
          (polarLocalIndex active.val i.val) (polarLocalIndex active.val j.val)).re := by
      funext y
      rw [blockEmbed_adjacent_apply, ite_eq_left hsupport]
      rfl
    rw [hfun, embeddedPolarComplexJet, ite_eq_left hsupport]
    exact globalPolarJet_source_error imag radial angular hab x hθ a _ _
  · have hfun : (fun y : Fin d → ℝ =>
        if imag then (blockEmbed (adjacentEmbedding active)
          (polarRotation (y radial) (y angular)) i j).im
        else (blockEmbed (adjacentEmbedding active)
          (polarRotation (y radial) (y angular)) i j).re) =
        fun _ => if imag then (0 : ℝ) else if i = j then 1 else 0 := by
      funext y
      rw [blockEmbed_adjacent_apply, ite_eq_right hsupport]
      cases imag <;> by_cases hij : i = j <;> simp [hij]
    rw [hfun, secondJet_const, embeddedPolarComplexJet, ite_eq_right hsupport]
    cases imag <;> by_cases hij : i = j <;>
      simp [JetClose, sparseJet, SecondJet.map, hij, Fin.val_inj]

/-- The sparse angular tables approximate the exact terminal phase in finite source directions. -/
theorem globalAngularJet_source_error {d : ℕ} (imag : Bool) (angular : Fin d)
    (x : Fin d → ℚ) (hθ : |(x angular : ℝ)| ≤ 1) (a : ℕ) :
    JetClose ((sparseJet (fun k : Fin d => some k.val)
      (globalAngularJet imag (x angular) a angular.val)).map (fun q : ℚ => (q : ℝ)))
      (secondJet (fun k : Fin d => (Pi.single k 1 : Fin d → ℝ))
        (fun y : Fin d → ℝ => if imag then (unitPhase (y angular)).im
          else (unitPhase (y angular)).re) (fun k => (x k : ℝ))) ((1 / 2 : ℝ) ^ a) := by
  have hf : ContDiff ℝ 2 (fun y : ℝ => if imag then Real.sin (2 * Real.pi * y)
      else Real.cos (2 * Real.pi * y)) := by
    cases imag
    · exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
    · exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hsource := secondJet_sparse (E := ℝ) (F := ℝ) (G := Fin d → ℝ)
    (fun _ : Unit => (1 : ℝ)) (fun k : Fin d => (Pi.single k 1 : Fin d → ℝ))
    (ContinuousLinearMap.proj angular) (fun k : Fin d => singleDirectionLookup angular.val k.val)
    (fun k => by
      by_cases hk : k = angular
      · subst k
        simp [singleDirectionLookup]
      · simp [singleDirectionLookup, Fin.val_inj, hk, Ne.symm hk])
    (hf.differentiable (by norm_num))
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num))
    (fun k => (x k : ℝ))
  simp only [ContinuousLinearMap.proj_apply] at hsource
  have hfun : (fun y : Fin d → ℝ => if imag then (unitPhase (y angular)).im
      else (unitPhase (y angular)).re) =
      fun y => if imag then Real.sin (2 * Real.pi * y angular)
        else Real.cos (2 * Real.pi * y angular) := by
    funext y
    cases imag
    · exact unitPhase_re (y angular)
    · exact unitPhase_im (y angular)
  rw [hfun, hsource, sparseJet_map _ (by simp only [Rat.cast_zero])]
  have h := sparseJet_close (fun k : Fin d => some k.val)
    (globalAngularJet_error imag (x angular) hθ a angular.val)
  simpa only [sparseJet] using h

private theorem phaseDiagonal_single_apply {n : ℕ} (active : Fin n) (θ : ℝ) (i j : Fin n) :
    phaseDiagonal (Pi.single active θ) i j =
      if i = j ∧ i = active then unitPhase θ else if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    by_cases hi : i = active
    · subst active
      simp [phaseDiagonal]
    · simp [phaseDiagonal, hi, unitPhase]
  · simp [phaseDiagonal, hij]

/-- The phase tables approximate each exact diagonal factor, including its identity complement. -/
theorem phaseFactorComplexJet_source_error {n d : ℕ} (imag : Bool)
    (active : Fin n) (angular : Fin d) (x : Fin d → ℚ) (hθ : |(x angular : ℝ)| ≤ 1)
    (a : ℕ) (i j : Fin n) :
    JetClose ((sparseJet (fun k : Fin d => some k.val)
      (phaseFactorComplexJet imag active.val angular.val (x angular) a i.val j.val)).map
        (fun q : ℚ => (q : ℝ)))
      (secondJet (fun k : Fin d => (Pi.single k 1 : Fin d → ℝ))
        (fun y : Fin d → ℝ => if imag then (phaseDiagonal (Pi.single active (y angular)) i j).im
          else (phaseDiagonal (Pi.single active (y angular)) i j).re) (fun k => (x k : ℝ)))
      ((1 / 2 : ℝ) ^ a) := by
  by_cases hsupport : i = j ∧ i = active
  · have hnat : i.val = j.val ∧ i.val = active.val :=
      ⟨congrArg Fin.val hsupport.1, congrArg Fin.val hsupport.2⟩
    have hfun : (fun y : Fin d → ℝ =>
        if imag then (phaseDiagonal (Pi.single active (y angular)) i j).im
        else (phaseDiagonal (Pi.single active (y angular)) i j).re) =
        fun y => if imag then (unitPhase (y angular)).im else (unitPhase (y angular)).re := by
      funext y
      rw [phaseDiagonal_single_apply, ite_eq_left hsupport]
    rw [hfun, phaseFactorComplexJet, ite_eq_left hnat]
    exact globalAngularJet_source_error imag angular x hθ a
  · have hnat : ¬(i.val = j.val ∧ i.val = active.val) := by
      simpa only [Fin.val_inj] using hsupport
    have hfun : (fun y : Fin d → ℝ =>
        if imag then (phaseDiagonal (Pi.single active (y angular)) i j).im
        else (phaseDiagonal (Pi.single active (y angular)) i j).re) =
        fun _ => if imag then (0 : ℝ) else if i = j then 1 else 0 := by
      funext y
      rw [phaseDiagonal_single_apply, ite_eq_right hsupport]
      cases imag <;> by_cases hij : i = j <;> simp [hij]
    rw [hfun, secondJet_const, phaseFactorComplexJet, ite_eq_right hnat]
    cases imag <;> by_cases hij : i = j <;>
      simp [JetClose, sparseJet, SecondJet.map, hij, Fin.val_inj]

end Sandwich
