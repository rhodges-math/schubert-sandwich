import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Joint.ShapeBounds

/-! # The degrees and leading coefficients exposed by a normalized coordinate frame -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

/-- A nonconstant layer contributes a root to each of its nonzero coordinate resultants. -/
theorem neffNormalizedProjection_degree_pos {p : Polynomial ℤ} (hp : p ≠ 0)
    (hn : 0 < p.natDegree) (coordinate : RootCoordinate) :
    0 < (neffCoordinateProjection p coordinate).natDegree := by
  let P := p.map (Int.castRingHom ℂ)
  have hPdeg : P.natDegree = p.natDegree := natDegree_map_eq_of_injective Int.cast_injective p
  have hdegree : P.degree ≠ 0 := by
    intro h
    have hz : P.natDegree = 0 := by rw [natDegree, h]; rfl
    exact hn.ne' (hPdeg.symm.trans hz)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P hdegree
  let R := neffCoordinateProjection p coordinate
  have hRoot := neffCoordinateProjection_isRoot hp hn hz coordinate
  have hR : R ≠ 0 := rootCoordinateResultant_ne_zero p p.natDegree hn le_rfl
    (leadingCoeff_ne_zero.mpr hp) coordinate
  by_contra! h
  have hConst : R = C (R.coeff 0) := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  change (R.map (Int.castRingHom ℝ)).IsRoot (coordinate.part z) at hRoot
  rw [hConst, map_C, IsRoot, eval_C] at hRoot
  have hCoeff : R.coeff 0 = 0 := Int.cast_eq_zero.mp hRoot
  exact hR (hConst.trans (by rw [hCoeff, C_0]))

/-- Denominator clearing preserves the factor degree and puts the positive denominator in the
leading word. -/
theorem neffNormalizedNumerator_degree_lead {p : Polynomial ℤ} (hp : p ≠ 0) (width : ℕ)
    (hWidth : ∀ j, |(p.coeff j : ℝ)| ≤ (2 : ℝ) ^ width) :
    let g := neffProjectionSplitNumerator p
    g ≠ 0 ∧ g.natDegree = (neffProjectionFactor p).natDegree ∧
      g.leadingCoeff = (p.leadingCoeff.natAbs : ℤ) := by
  intro g
  let f := neffProjectionFactor p
  let n := p.leadingCoeff.natAbs
  have hP : p.map (Int.castRingHom ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp
  have hF : f.Monic := (monicDetSquarefree_monic_dvd hP).1
  have hN : n ≠ 0 := Int.natAbs_ne_zero.mpr (leadingCoeff_ne_zero.mpr hp)
  have hC : C (n : ℚ) ≠ 0 := C_ne_zero.mpr (Nat.cast_ne_zero.mpr hN)
  have hMap : g.map (Int.castRingHom ℚ) = C (n : ℚ) * f :=
    (neffProjectionSplitNumerator_spec hp width hWidth).1
  constructor
  · intro h
    rw [h, Polynomial.map_zero] at hMap
    exact (mul_ne_zero hC hF.ne_zero) hMap.symm
  constructor
  · rw [← natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective g,
      hMap, natDegree_mul hC hF.ne_zero, natDegree_C, zero_add]
  · have h := congrArg (fun R : Polynomial ℚ => R.leadingCoeff) hMap
    change (g.map (Int.castRingHom ℚ)).leadingCoeff = (C (n : ℚ) * f).leadingCoeff at h
    rw [leadingCoeff_map_of_injective Int.cast_injective, leadingCoeff_mul, leadingCoeff_C,
      hF.leadingCoeff,
      mul_one] at h
    have hInjective : Function.Injective (fun a : ℤ => (a : ℚ)) := Int.cast_injective
    apply hInjective
    change (g.leadingCoeff : ℚ) = ((n : ℤ) : ℚ)
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using h

/-- The squarefree factor uses no more coefficient rows than its source. -/
theorem neffNormalizedFactor_degree_le {p : Polynomial ℤ} (hp : p ≠ 0) :
    (neffProjectionFactor p).natDegree ≤ p.natDegree := by
  have hP : p.map (Int.castRingHom ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr hp
  exact (natDegree_le_of_dvd (monicDetSquarefree_monic_dvd hP).2 hP).trans natDegree_map_le

end RelativizedClasses
