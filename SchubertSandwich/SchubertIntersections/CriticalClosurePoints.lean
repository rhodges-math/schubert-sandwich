import SchubertSandwich.SchubertIntersections.CriticalEquationEvaluation
import SchubertSandwich.SchubertIntersections.BoundaryImages

/-!
# Complex points of the algebraic critical closure

The closed critical-locus closure agrees with the polynomial Jacobian
equation at every open-incidence coordinate point. Outside boundary images,
every complex point of its proper parameter image therefore comes from a
genuine singular-Jacobian coordinate point.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties Schubert

/-- Complex pairs on the algebraic critical parameter image. -/
def criticalParameters {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    Set (Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :=
  {gh | pairPoint gh.1 gh.2 (IsLocalRing.closedPoint ℂ) ∈
    criticalParameterLocus u v w hbalanced}

/-- Critical-image membership lifts to an complex flag in the critical closure. -/
theorem mem_criticalParameters_iff {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    gh ∈ criticalParameters u v w hbalanced ↔
      ∃ P : CoordinateFlag ℂ n, ambientPoint P gh.1 gh.2 (IsLocalRing.closedPoint ℂ) ∈
        (criticalClosureIdeal u v w hbalanced).support :=
  subschemeProjection.mem_range_iff (criticalClosureIdeal u v w hbalanced) gh.1 gh.2

/-- The critical closure still lies in the three Schubert incidence conditions. -/
theorem criticalClosureIdeal.support_subset {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    ((criticalClosureIdeal u v w hbalanced).support : Set (ambient ℂ n)) ⊆
      (incidenceIdeal (schubertVariety ℂ n u) (schubertVariety ℂ n v)
        (schubertVariety ℂ n w)).support := by
  simpa only [criticalClosureIdeal, chartZeroClosureIdeal,
    Scheme.IdealSheafData.coe_support_vanishingIdeal] using
    chartZeroClosure_subset_incidence (schubertVariety ℂ n u) (schubertVariety ℂ n v)
      (schubertVariety ℂ n w) u v w (chartJacobianFunction u v w hbalanced)

/-- On open-incidence coordinates, the critical closure
is precisely the Jacobian equation. -/
theorem cellPoint_mem_criticalClosure_iff {n : ℕ} {u v w : Equiv.Perm (Fin n)}
    (c : CellIncidenceCoordinates u v w)
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    ambientPoint (cellFlag u c.first) (cellIncidenceParameters c).1
      (cellIncidenceParameters c).2 (IsLocalRing.closedPoint ℂ) ∈
      (criticalClosureIdeal u v w hbalanced).support ↔
        MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
          (incidenceJacobianPolynomial u v w hbalanced) = 0 := by
  let I₁ := schubertVariety ℂ n u
  let I₂ := schubertVariety ℂ n v
  let I₃ := schubertVariety ℂ n w
  let f := chartJacobianFunction u v w hbalanced
  let q := cellChartPoint c
  have hp : chartInclusion ℂ u v w (q (IsLocalRing.closedPoint ℂ)) =
      ambientPoint (cellFlag u c.first) (cellIncidenceParameters c).1
        (cellIncidenceParameters c).2 (IsLocalRing.closedPoint ℂ) :=
    congrArg (fun p : Spec (CommRingCat.of ℂ) ⟶ ambient ℂ n =>
      p (IsLocalRing.closedPoint ℂ)) (cellChartPoint_chartInclusion c)
  have hinc : chartInclusion ℂ u v w (q (IsLocalRing.closedPoint ℂ)) ∈
      (incidenceIdeal I₁ I₂ I₃).support := by
    rw [hp]
    apply (ambientPoint_mem_incidenceIdeal_support I₁ I₂ I₃ _ _ _).mpr
    exact openCellIncidence_subset_incidence u v w (cellIncidencePoint c).prop
  have hsupport : ((criticalClosureIdeal u v w hbalanced).support : Set (ambient ℂ n)) =
      (chartZeroClosure I₁ I₂ I₃ u v w f : Set (ambient ℂ n)) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  calc
    _ ↔ ambientPoint (cellFlag u c.first) (cellIncidenceParameters c).1
        (cellIncidenceParameters c).2 (IsLocalRing.closedPoint ℂ) ∈
        (chartZeroClosure I₁ I₂ I₃ u v w f : Set (ambient ℂ n)) := by
      exact Iff.of_eq (congrArg (fun S : Set (ambient ℂ n) =>
        ambientPoint (cellFlag u c.first) (cellIncidenceParameters c).1
          (cellIncidenceParameters c).2 (IsLocalRing.closedPoint ℂ) ∈ S) hsupport)
    _ ↔ q (IsLocalRing.closedPoint ℂ) ∈ chartZeroIncidence I₁ I₂ I₃ u v w f := by
      rw [← hp]
      change q (IsLocalRing.closedPoint ℂ) ∈
        (chartInclusion ℂ u v w) ⁻¹' (chartZeroClosure I₁ I₂ I₃ u v w f : Set _) ↔ _
      rw [preimage_chartZeroClosure]
      rfl
    _ ↔ q (IsLocalRing.closedPoint ℂ) ∈ (chartAmbient ℂ u v w).zeroLocus {f} := by
      exact ⟨And.left, fun h => ⟨h, hinc⟩⟩
    _ ↔ pointEvaluation q f = 0 := point_mem_zeroLocus_singleton q f
    _ ↔ _ := by rw [pointEvaluation_chartJacobianFunction c hbalanced]

/-- A nonboundary critical parameter has cell/Borel coordinates with singular Jacobian. -/
theorem exists_criticalCoordinates_on_critical {n : ℕ}
    (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    {gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hcrit : gh ∈ criticalParameters u v w hbalanced)
    (hfree : gh ∉ boundaryParameters u v w) :
    ∃ c : CellIncidenceCoordinates u v w, cellIncidenceParameters c = gh ∧
      MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
        (incidenceJacobianPolynomial u v w hbalanced) = 0 := by
  obtain ⟨P, hP⟩ := (mem_criticalParameters_iff u v w hbalanced gh).mp hcrit
  have hX := (ambientPoint_mem_incidenceIdeal_support (schubertVariety ℂ n u)
    (schubertVariety ℂ n v) (schubertVariety ℂ n w) P gh.1 gh.2).mp
      (criticalClosureIdeal.support_subset u v w hbalanced hP)
  have hopen := mem_openCellIncidence_of_not_boundary u v w hX hfree
  obtain ⟨c, hc⟩ := cellIncidencePoint_surjective u v w ⟨(P, gh), hopen⟩
  have hparameters : cellIncidenceParameters c = gh :=
    congrArg (fun q : openCellIncidence u v w => q.val.2) hc
  have hflag : cellFlag u c.first = P :=
    congrArg (fun q : openCellIncidence u v w => q.val.1) hc
  refine ⟨c, hparameters, (cellPoint_mem_criticalClosure_iff c hbalanced).mp ?_⟩
  simpa only [hparameters, hflag] using hP

end SchubertIntersections.AlgebraicIncidence
