import SchubertSandwich.DyadicEvaluation.Rotations.FactorData
import SchubertSandwich.DyadicEvaluation.Rotations.GlobalJetEstimates

/-!
# Uniform norm bounds for rational matrix factors

Adjacent insertion and identity complements preserve the local bounds. Realification only
changes signs, and adjoints become transposes. Thus every rational mixed factor has one fixed
entrywise derivative bound, independent of precision and matrix or source dimension.
-/

namespace DyadicEvaluation

open RationalRotations

/-- Adjacent insertion and its identity complement preserve the rational polar entry bound. -/
theorem embeddedPolarComplexJet_bound (imag : Bool) (active radial angular : ℕ)
    (r θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a i j : ℕ) :
    JetBound ((embeddedPolarComplexJet imag active radial angular r θ a i j).map
      (fun q : ℚ => (q : ℝ))) 4160 := by
  unfold embeddedPolarComplexJet
  split
  · exact globalPolarJet_bound imag r θ hθ a radial angular _ _
  · cases imag <;> by_cases hij : i = j <;>
      norm_num [JetBound, SecondJet.map, hij]

/-- Realification preserves the common rational polar derivative entry bound. -/
theorem embeddedPolarRealJet_bound (n active radial angular : ℕ)
    (r θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a i j : ℕ) :
    JetBound ((embeddedPolarRealJet n active radial angular r θ a i j).map
      (fun q : ℚ => (q : ℝ))) 4160 := by
  unfold embeddedPolarRealJet
  split_ifs
  · exact embeddedPolarComplexJet_bound false active radial angular r θ hθ a _ _
  · have h := (embeddedPolarComplexJet_bound true active radial angular r θ hθ a
      (i % n) (j % n)).neg
    convert h using 1
    ext <;> simp only [SecondJet.map, Rat.cast_neg]
  · exact embeddedPolarComplexJet_bound true active radial angular r θ hθ a _ _

/-- The whole finite realified rational polar table has a common entrywise derivative bound. -/
theorem embeddedPolarJet_bound (n d active radial angular : ℕ)
    (r θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    MatrixJetBound (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ))
      (embeddedPolarJet n active radial angular r θ a))) 4160 := by
  intro i j
  have h := embeddedPolarRealJet_bound n active radial angular r θ hθ a i j
  exact ⟨h.1, fun u => h.2.1 u, fun u v => h.2.2 u v⟩

/-- Diagonal phase insertion and its identity complement preserve the angular entry bound. -/
theorem phaseFactorComplexJet_bound (imag : Bool) (active angular : ℕ)
    (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a i j : ℕ) :
    JetBound ((phaseFactorComplexJet imag active angular θ a i j).map
      (fun q : ℚ => (q : ℝ))) 65 := by
  unfold phaseFactorComplexJet
  split
  · exact globalAngularJet_bound imag θ hθ a angular
  · cases imag <;> by_cases hij : i = j <;>
      norm_num [JetBound, SecondJet.map, hij]

/-- Realification preserves the rational terminal phase derivative entry bound. -/
theorem phaseFactorRealJet_bound (n active angular : ℕ)
    (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a i j : ℕ) :
    JetBound ((phaseFactorRealJet n active angular θ a i j).map
      (fun q : ℚ => (q : ℝ))) 65 := by
  unfold phaseFactorRealJet
  split_ifs
  · exact phaseFactorComplexJet_bound false active angular θ hθ a _ _
  · have h := (phaseFactorComplexJet_bound true active angular θ hθ a (i % n) (j % n)).neg
    convert h using 1
    ext <;> simp only [SecondJet.map, Rat.cast_neg]
  · exact phaseFactorComplexJet_bound true active angular θ hθ a _ _

/-- The whole finite realified rational phase table has a common derivative entry bound. -/
theorem phaseFactorJet_bound (n d active angular : ℕ)
    (θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    MatrixJetBound (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ))
      (phaseFactorJet n active angular θ a))) 65 := by
  intro i j
  have h := phaseFactorRealJet_bound n active angular θ hθ a i j
  exact ⟨h.1, fun u => h.2.1 u, fun u v => h.2.2 u v⟩

/-- Every rational polar, phase or adjoint factor fits one common derivative entry bound. -/
theorem rotationFactorJet_bound (phase adjoint : Bool) (n d active radial angular : ℕ)
    (r θ : ℚ) (hθ : |(θ : ℝ)| ≤ 1) (a : ℕ) :
    MatrixJetBound (matrixJetOfNat (2 * n) d (natMatrixJetMap (fun q : ℚ => (q : ℝ))
      (rotationFactorJet phase adjoint n active radial angular r θ a))) 4160 := by
  have hpole := embeddedPolarJet_bound n d active radial angular r θ hθ a
  have hphase := (phaseFactorJet_bound n d active angular θ hθ a).mono
    (by norm_num : (65 : ℝ) ≤ 4160)
  cases phase <;> cases adjoint
  · exact hpole
  · change MatrixJetBound (matrixJetOfNat (2 * n) d
      (natMatrixJetMap (fun q : ℚ => (q : ℝ)) (natMatrixJetTranspose _))) _
    rw [natMatrixJetTranspose_map, matrixJetOfNat_transpose]
    exact hpole.transpose
  · exact hphase
  · change MatrixJetBound (matrixJetOfNat (2 * n) d
      (natMatrixJetMap (fun q : ℚ => (q : ℝ)) (natMatrixJetTranspose _))) _
    rw [natMatrixJetTranspose_map, matrixJetOfNat_transpose]
    exact hphase.transpose

end DyadicEvaluation
