import SchubertSandwich.Paper.RotationEvaluation
import SchubertSandwich.DyadicEvaluation.Arithmetic.FiniteRealBlocks
import SchubertSandwich.CompactIncidence.PolarSmoothness

/-!
# Exact realified factor error transport

The finite row-major realification uses the same entries and signs as the rational factor
tables. Scalar source-derivative error estimates therefore give full matrix-jet error bounds.
-/

noncomputable section

namespace Sandwich

open RationalRotations DyadicEvaluation CompactIncidence
open scoped Matrix.Norms.Frobenius

private theorem realified_jet_adjoint {ι E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (directions : ι → E)
    {f : E → Matrix (Fin n) (Fin n) ℂ} (hf : ContDiff ℝ 2 f) (x : E) :
    secondJet directions (fun y => complexRealFinMatrix (star (f y))) x =
      (secondJet directions (fun y => complexRealFinMatrix (f y)) x).map Matrix.transpose := by
  have hs := contDiff_matrix_star hf
  have hstar := secondJet_adjoint directions (hf.differentiable (by norm_num))
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hreal := secondJet_complexRealFinMatrix directions (hf.differentiable (by norm_num))
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  calc
    _ = (secondJet directions (fun y => star (f y)) x).map complexRealFinMatrix :=
      secondJet_complexRealFinMatrix directions (hs.differentiable (by norm_num))
        ((hs.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
    _ = ((secondJet directions f x).map star).map complexRealFinMatrix :=
      congrArg (fun J => J.map complexRealFinMatrix) hstar
    _ = ((secondJet directions f x).map complexRealFinMatrix).map Matrix.transpose :=
      complexRealFinJet_adjoint _
    _ = _ := congrArg (fun J => J.map Matrix.transpose) hreal.symm

private theorem realified_jet_entry {ι E : Type*} {n : ℕ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (directions : ι → E)
    {f : E → Matrix (Fin n) (Fin n) ℂ} (hf : ContDiff ℝ 2 f) (x : E)
    (i j : Fin (2 * n)) :
    matrixEntryJet (secondJet directions (fun y => complexRealFinMatrix (f y)) x) i j =
      if i.divNat = j.divNat then
        secondJet directions (fun y => (f y i.modNat j.modNat).re) x
      else if i.divNat = 0 then
        (secondJet directions (fun y => (f y i.modNat j.modNat).im) x).map Neg.neg
      else secondJet directions (fun y => (f y i.modNat j.modNat).im) x := by
  have hreal : ContDiff ℝ 2 (fun y => complexRealFinMatrix (f y)) := by
    have h := (complexRealFinMatrixCLM n).contDiff.comp hf
    convert h using 1
    funext y
    exact (complexRealFinMatrixCLM_apply (f y)).symm
  have he := secondJet_matrix_entry directions hreal x i j
  have he' : matrixEntryJet (secondJet directions (fun y => complexRealFinMatrix (f y)) x) i j =
      secondJet directions (fun y => complexRealFinMatrix (f y) i j) x := by
    convert he.symm using 1
    rfl
  rw [he']
  by_cases hrow : i.divNat = j.divNat
  · rw [ite_eq_left hrow]
    have hfun : (fun y => complexRealFinMatrix (f y) i j) =
        fun y => (f y i.modNat j.modNat).re := by
      funext y
      simp only [complexRealFinMatrix_apply, realBlockEntry, ite_eq_left hrow]
    rw [hfun]
  · rw [ite_eq_right hrow]
    by_cases hupper : i.divNat = 0
    · rw [ite_eq_left hupper]
      have hfun : (fun y => complexRealFinMatrix (f y) i j) =
          fun y => -(f y i.modNat j.modNat).im := by
        funext y
        simp only [complexRealFinMatrix_apply, realBlockEntry,
          ite_eq_right hrow, ite_eq_left hupper]
      rw [hfun, secondJet_neg]
    · rw [ite_eq_right hupper]
      have hfun : (fun y => complexRealFinMatrix (f y) i j) =
          fun y => (f y i.modNat j.modNat).im := by
        funext y
        simp only [complexRealFinMatrix_apply, realBlockEntry,
          ite_eq_right hrow, ite_eq_right hupper]
      rw [hfun]

/-- The complete rational embedded polar table approximates its realified matrix jet. -/
theorem embeddedPolarJet_source_error {n d : ℕ} (active : Fin (n - 1))
    (radial angular : Fin d) (hab : radial ≠ angular) (x : Fin d → ℚ)
    (hθ : |(x angular : ℝ)| ≤ 1) (a : ℕ) :
    MatrixJetClose (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ))
      (embeddedPolarJet n active.val radial.val angular.val (x radial) (x angular) a)))
      (secondJet (fun k : Fin d => (Pi.single k 1 : Fin d → ℝ))
        (fun y : Fin d → ℝ => complexRealFinMatrix (blockEmbed (adjacentEmbedding active)
          (polarRotation (y radial) (y angular)))) (fun k => (x k : ℝ)))
      ((1 / 2 : ℝ) ^ a) := by
  have hf : ContDiff ℝ 2 (fun y : Fin d → ℝ => blockEmbed (adjacentEmbedding active)
      (polarRotation (y radial) (y angular))) := by
    have h := (contDiff_blockEmbed (adjacentEmbedding active) 2).comp
      ((contDiff_polarMap 2).comp (coordinatePairCLM radial angular).contDiff)
    convert h using 1
    rfl
  intro i j
  rw [realified_jet_entry _ hf]
  change JetClose ((sparseJet (fun k : Fin d => some k.val)
    (embeddedPolarRealJet n active.val radial.val angular.val (x radial) (x angular)
      a i.val j.val)).map (fun q : ℚ => (q : ℝ))) _ _
  by_cases hrow : i.divNat = j.divNat
  · have hrowNat : i.val / n = j.val / n := congrArg Fin.val hrow
    rw [embeddedPolarRealJet, ite_eq_left hrowNat, ite_eq_left hrow]
    have h := embeddedPolarComplexJet_source_error false active radial angular hab x hθ a
      i.modNat j.modNat
    convert h using 1 <;> rfl
  · have hrowNat : i.val / n ≠ j.val / n := fun h => hrow (Fin.ext h)
    rw [embeddedPolarRealJet, ite_eq_right hrowNat, ite_eq_right hrow]
    by_cases hupper : i.divNat = 0
    · have hupperNat : i.val / n = 0 := congrArg Fin.val hupper
      rw [ite_eq_left hupperNat, ite_eq_left hupper]
      have h := (embeddedPolarComplexJet_source_error true active radial angular hab x hθ a
        i.modNat j.modNat).neg
      convert h using 1 <;> ext <;>
        simp only [sparseJet, SecondJet.map, Rat.cast_neg, Fin.modNat, ↓reduceIte]
    · have hupperNat : i.val / n ≠ 0 := fun h => hupper (Fin.ext h)
      rw [ite_eq_right hupperNat, ite_eq_right hupper]
      have h := embeddedPolarComplexJet_source_error true active radial angular hab x hθ a
        i.modNat j.modNat
      convert h using 1 <;> rfl

/-- The complete rational phase table approximates its realified diagonal factor jet. -/
theorem phaseFactorJet_source_error {n d : ℕ} (active : Fin n) (angular : Fin d)
    (x : Fin d → ℚ) (hθ : |(x angular : ℝ)| ≤ 1) (a : ℕ) :
    MatrixJetClose (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ))
      (phaseFactorJet n active.val angular.val (x angular) a)))
      (secondJet (fun k : Fin d => (Pi.single k 1 : Fin d → ℝ))
        (fun y : Fin d → ℝ => complexRealFinMatrix (phaseDiagonal (Pi.single active (y angular))))
        (fun k => (x k : ℝ))) ((1 / 2 : ℝ) ^ a) := by
  have hs : ContDiff ℝ 2 (fun y : Fin d → ℝ => (Pi.single active (y angular) : Fin n → ℝ)) :=
    (contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) 2 active).comp
      (contDiff_apply ℝ ℝ angular)
  have hf : ContDiff ℝ 2 (fun y : Fin d → ℝ =>
      phaseDiagonal (Pi.single active (y angular))) := (contDiff_phaseDiagonal 2).comp hs
  intro i j
  rw [realified_jet_entry _ hf]
  change JetClose ((sparseJet (fun k : Fin d => some k.val)
    (phaseFactorRealJet n active.val angular.val (x angular) a i.val j.val)).map
      (fun q : ℚ => (q : ℝ))) _ _
  by_cases hrow : i.divNat = j.divNat
  · have hrowNat : i.val / n = j.val / n := congrArg Fin.val hrow
    rw [phaseFactorRealJet, ite_eq_left hrowNat, ite_eq_left hrow]
    have h := phaseFactorComplexJet_source_error false active angular x hθ a i.modNat j.modNat
    convert h using 1 <;> rfl
  · have hrowNat : i.val / n ≠ j.val / n := fun h => hrow (Fin.ext h)
    rw [phaseFactorRealJet, ite_eq_right hrowNat, ite_eq_right hrow]
    by_cases hupper : i.divNat = 0
    · have hupperNat : i.val / n = 0 := congrArg Fin.val hupper
      rw [ite_eq_left hupperNat, ite_eq_left hupper]
      have h := (phaseFactorComplexJet_source_error true active angular x hθ a
        i.modNat j.modNat).neg
      convert h using 1 <;> ext <;>
        simp only [sparseJet, SecondJet.map, Rat.cast_neg, Fin.modNat, ↓reduceIte]
    · have hupperNat : i.val / n ≠ 0 := fun h => hupper (Fin.ext h)
      rw [ite_eq_right hupperNat, ite_eq_right hupper]
      have h := phaseFactorComplexJet_source_error true active angular x hθ a i.modNat j.modNat
      convert h using 1 <;> rfl

/-- Mixed-stream polar factors, including adjoints, approximate the realified factors. -/
theorem rotationFactorJet_polar_source_error {n d : ℕ} (adjoint : Bool)
    (active : Fin (n - 1)) (radial angular : Fin d) (hab : radial ≠ angular)
    (x : Fin d → ℚ) (hθ : |(x angular : ℝ)| ≤ 1) (a : ℕ) :
    MatrixJetClose (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ))
      (rotationFactorJet false adjoint n active.val radial.val angular.val
        (x radial) (x angular) a)))
      (secondJet (fun k : Fin d => (Pi.single k 1 : Fin d → ℝ))
        (fun y : Fin d → ℝ => complexRealFinMatrix (if adjoint then
          star (blockEmbed (adjacentEmbedding active) (polarRotation (y radial) (y angular)))
          else blockEmbed (adjacentEmbedding active) (polarRotation (y radial) (y angular))))
        (fun k => (x k : ℝ))) ((1 / 2 : ℝ) ^ a) := by
  have h := embeddedPolarJet_source_error active radial angular hab x hθ a
  cases adjoint
  · exact h
  · have hf : ContDiff ℝ 2 (fun y : Fin d → ℝ => blockEmbed (adjacentEmbedding active)
        (polarRotation (y radial) (y angular))) := by
      have hs := (contDiff_blockEmbed (adjacentEmbedding active) 2).comp
        ((contDiff_polarMap 2).comp (coordinatePairCLM radial angular).contDiff)
      convert hs using 1
      rfl
    change MatrixJetClose (matrixJetOfNat (2 * n) d
      (natMatrixJetMap (fun q : ℚ => (q : ℝ)) (natMatrixJetTranspose _))) _ _
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [natMatrixJetTranspose_map, matrixJetOfNat_transpose]
    rw [realified_jet_adjoint _ hf]
    exact h.transpose

/-- Mixed-stream terminal phases, including adjoints, approximate the exact diagonal factors. -/
theorem rotationFactorJet_phase_source_error {n d : ℕ} (adjoint : Bool)
    (active : Fin n) (angular : Fin d) (radial : ℕ) (r : ℚ)
    (x : Fin d → ℚ) (hθ : |(x angular : ℝ)| ≤ 1) (a : ℕ) :
    MatrixJetClose (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ))
      (rotationFactorJet true adjoint n active.val radial angular.val r (x angular) a)))
      (secondJet (fun k : Fin d => (Pi.single k 1 : Fin d → ℝ))
        (fun y : Fin d → ℝ => complexRealFinMatrix (if adjoint then
          star (phaseDiagonal (Pi.single active (y angular)))
          else phaseDiagonal (Pi.single active (y angular)))) (fun k => (x k : ℝ)))
      ((1 / 2 : ℝ) ^ a) := by
  have h := phaseFactorJet_source_error active angular x hθ a
  cases adjoint
  · exact h
  · have hs : ContDiff ℝ 2
        (fun y : Fin d → ℝ => (Pi.single active (y angular) : Fin n → ℝ)) :=
      (contDiff_single (𝕜 := ℝ) (F' := fun _ : Fin n => ℝ) 2 active).comp
        (contDiff_apply ℝ ℝ angular)
    have hf : ContDiff ℝ 2 (fun y : Fin d → ℝ =>
        phaseDiagonal (Pi.single active (y angular))) := (contDiff_phaseDiagonal 2).comp hs
    change MatrixJetClose (matrixJetOfNat (2 * n) d
      (natMatrixJetMap (fun q : ℚ => (q : ℝ)) (natMatrixJetTranspose _))) _ _
    simp only [↓reduceIte]
    rw [natMatrixJetTranspose_map, matrixJetOfNat_transpose]
    rw [realified_jet_adjoint _ hf]
    exact h.transpose

end Sandwich
