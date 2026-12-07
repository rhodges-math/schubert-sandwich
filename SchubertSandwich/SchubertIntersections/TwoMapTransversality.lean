import SchubertSandwich.SchubertIntersections.TwoMapCellCoordinates
import SchubertSandwich.SchubertIntersections.BalancedIncidenceFibers

/-! # Generic transversality of the diagonal and independently translated cells

The diagonal/product incidence has polynomial cell--Borel coordinates. Removing
the closed critical projection and the finitely many shorter-cell images leaves
a nonempty principal open of parameters. Over this open every intersection is a
finite set of simple points in the three open cells.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation
open scoped Classical

/-- A nonexceptional diagonal/product point has unique nonsingular fiber coordinates. -/
theorem diagonalProduct_regular_coordinates {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (q : diagonalProductFiber (schubertSet u) (schubertSet v) (schubertSet w) ρ gh)
    (hgood : (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2) ∉ exceptionalParameters u v w hb) :
    ∃! c : CellIncidenceCoordinates u v w,
      (cellIncidencePoint c).val = (q.val.1, (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) ∧
      cellFlag v c.second = q.val.2.1 ∧ cellFlag w c.third = q.val.2.2 ∧
      PolynomialSystems.IsSimpleRoot
        (incidenceFiberSystem u v w hb (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2))
        (cellIncidenceAffineCoordinates c) ∧
      MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
        (incidenceJacobianPolynomial u v w hb) ≠ 0 := by
  let P := (framedSchubertIntersectionEquiv u v w ρ gh).symm
    (schubertDiagonalProductEquiv u v w ρ gh q)
  let point : schubertIncidence u v w := ⟨(P.val, (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)), P.prop⟩
  obtain ⟨c, hJ, hc⟩ := regularCellImage_of_not_exceptional u v w hb point hgood
  have hval : (cellIncidencePoint c).val = (q.val.1, (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) := by
    have h := congrArg Subtype.val hc
    change (cellIncidencePoint c).val =
      (flagTransport n (ρ⁻¹, flagTransport n (ρ, q.val.1)), (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) at h
    simpa only [flagTransport_inv_mul] using h
  have hfirst : cellFlag u c.first = q.val.1 := congrArg Prod.fst hval
  have hparameters : cellIncidenceParameters c = (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2) :=
    congrArg Prod.snd hval
  have hsecond : cellFlag v c.second = q.val.2.1 := by
    have h := cellIncidencePoint_secondFlag c
    change flagTransport n ((cellIncidenceParameters c).1⁻¹, cellFlag u c.first) =
      cellFlag v c.second at h
    rw [hparameters, hfirst, diagonalProduct_second q.prop] at h
    exact h.symm
  have hthird : cellFlag w c.third = q.val.2.2 := by
    have h := cellIncidencePoint_thirdFlag c
    change flagTransport n ((cellIncidenceParameters c).2⁻¹, cellFlag u c.first) =
      cellFlag w c.third at h
    rw [hparameters, hfirst, diagonalProduct_third q.prop] at h
    exact h.symm
  refine ⟨c, ⟨hval, hsecond, hthird, ?_, hJ⟩, ?_⟩
  · rw [← hparameters]
    exact cellIncidenceCoordinates_isSimpleRoot hb c hJ
  · intro d hd
    have hopen : q.val ∈ diagonalProductFiber (Set.range (cellFlag (R := ℂ) u))
        (Set.range (cellFlag (R := ℂ) v)) (Set.range (cellFlag (R := ℂ) w)) ρ gh :=
      ⟨⟨c.first, hfirst⟩, ⟨c.second, hsecond⟩, ⟨c.third, hthird⟩, q.prop.2.2.2⟩
    obtain ⟨e, _, he⟩ := (diagonalProduct_cells_coordinates u v w ρ gh q.val).mp hopen
    exact (he d ⟨hd.1, hd.2.1, hd.2.2.1⟩).trans
      (he c ⟨hval, hsecond, hthird⟩).symm

/-- The two-map Kleiman instance for balanced Schubert cells: a common nonempty
principal open has finite simple fibers and no boundary-cell intersections. -/
theorem twoMapTransversality {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hb : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)))
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    ∃ p : MvPolynomial (MatrixPairIndex n) ℂ, p ≠ 0 ∧
      (polynomialParameterOpen p).Nonempty ∧
      ∀ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
        MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0 →
        (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2) ∉ exceptionalParameters u v w hb ∧
        (diagonalProductFiber (schubertSet u) (schubertSet v) (schubertSet w) ρ gh).Finite ∧
        diagonalProductFiber (schubertBoundarySet u) (schubertSet v)
          (schubertSet w) ρ gh = ∅ ∧
        diagonalProductFiber (schubertSet u) (schubertBoundarySet v)
          (schubertSet w) ρ gh = ∅ ∧
        diagonalProductFiber (schubertSet u) (schubertSet v)
          (schubertBoundarySet w) ρ gh = ∅ ∧
        ∀ q : diagonalProductFiber (schubertSet u) (schubertSet v) (schubertSet w) ρ gh,
          ∃! c : CellIncidenceCoordinates u v w,
            (cellIncidencePoint c).val = (q.val.1, (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) ∧
            cellFlag v c.second = q.val.2.1 ∧ cellFlag w c.third = q.val.2.2 ∧
            PolynomialSystems.IsSimpleRoot
              (incidenceFiberSystem u v w hb (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2))
              (cellIncidenceAffineCoordinates c) ∧
            MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
              (incidenceJacobianPolynomial u v w hb) ≠ 0 := by
  obtain ⟨q, hq, hclassify⟩ := exists_exceptionalPolynomial u v w hb
  let p := leftMultiplyParameterPolynomial (ρ⁻¹).val q
  have hp : p ≠ 0 := leftMultiplyParameterPolynomial_ne_zero ρ⁻¹ hq
  refine ⟨p, hp, (isPathConnected_polynomialParameterOpen hp).nonempty, ?_⟩
  intro gh hgh
  have hgood : (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2) ∉ exceptionalParameters u v w hb := by
    apply hclassify
    rwa [leftMultiplyParameterPolynomial.aeval_entries] at hgh
  have hboundary : (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2) ∉ boundaryParameters u v w :=
    fun h => hgood ((mem_exceptionalParameters_iff u v w hb _).mpr (Or.inl h))
  obtain ⟨hb₁, hb₂, hb₃⟩ := diagonalProduct_boundaries_empty u v w ρ gh hboundary
  have hfinite := schubertIntersectionSet.finite_on_good u v w hb
    (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2) hgood
  let e := (schubertDiagonalProductEquiv u v w ρ gh).trans
    (framedSchubertIntersectionEquiv u v w ρ gh).symm
  have : Finite (schubertIntersectionSet u v w (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) :=
    hfinite.to_subtype
  have : Finite (diagonalProductFiber (schubertSet u) (schubertSet v)
      (schubertSet w) ρ gh) := Finite.of_injective e e.injective
  exact ⟨hgood, Set.toFinite _, hb₁, hb₂, hb₃,
    fun z => diagonalProduct_regular_coordinates u v w hb ρ gh z hgood⟩

end SchubertIntersections
