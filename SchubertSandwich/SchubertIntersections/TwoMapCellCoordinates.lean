import SchubertSandwich.SchubertIntersections.TwoMapIncidence

/-! # Coordinates of the diagonal/product cell fiber

Three cell coordinates and two upper triangular frame factors parametrize the
fiber product of the diagonal first cell and the independently translated
second and third cells. The two matrix parameters are the incidence projection.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

/-- Points of the diagonal/product cell fiber have unique three-cell and two-Borel coordinates. -/
theorem diagonalProduct_cells_coordinates {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (q : CoordinateFlag ℂ n × (CoordinateFlag ℂ n × CoordinateFlag ℂ n)) :
    q ∈ diagonalProductFiber (Set.range (cellFlag (R := ℂ) u))
        (Set.range (cellFlag (R := ℂ) v)) (Set.range (cellFlag (R := ℂ) w)) ρ gh ↔
      ∃! c : CellIncidenceCoordinates u v w,
        (cellIncidencePoint c).val = (q.1, (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) ∧
        cellFlag v c.second = q.2.1 ∧ cellFlag w c.third = q.2.2 := by
  constructor
  · intro hq
    have h₂ := diagonalProduct_second hq
    have h₃ := diagonalProduct_third hq
    let point : openCellIncidence u v w :=
      ⟨(q.1, (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)), hq.1, by
        change flagTransport n ((ρ⁻¹ * gh.1)⁻¹, q.1) ∈ Set.range (cellFlag (R := ℂ) v)
        rw [h₂]
        exact hq.2.1, by
        change flagTransport n ((ρ⁻¹ * gh.2)⁻¹, q.1) ∈ Set.range (cellFlag (R := ℂ) w)
        rw [h₃]
        exact hq.2.2.1⟩
    obtain ⟨c, hc⟩ := cellIncidencePoint_surjective u v w point
    have hpoint : (cellIncidencePoint c).val = (q.1, (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) :=
      congrArg Subtype.val hc
    have hsecond : cellFlag v c.second = q.2.1 := by
      rw [← cellIncidencePoint_secondFlag, hc]
      exact h₂
    have hthird : cellFlag w c.third = q.2.2 := by
      rw [← cellIncidencePoint_thirdFlag, hc]
      exact h₃
    refine ⟨c, ⟨hpoint, hsecond, hthird⟩, ?_⟩
    intro d hd
    exact cellIncidencePoint_injective u v w (Subtype.ext (hd.1.trans hpoint.symm))
  · rintro ⟨c, ⟨hc, hsecond, hthird⟩, _⟩
    have hfirst : cellFlag u c.first = q.1 := congrArg Prod.fst hc
    have hparameters : cellIncidenceParameters c = (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2) :=
      congrArg Prod.snd hc
    have h₂ : flagTransport n ((ρ⁻¹ * gh.1)⁻¹, q.1) = q.2.1 := by
      have h := cellIncidencePoint_secondFlag c
      change flagTransport n ((cellIncidenceParameters c).1⁻¹, cellFlag u c.first) =
        cellFlag v c.second at h
      rwa [hparameters, hfirst, hsecond] at h
    have h₃ : flagTransport n ((ρ⁻¹ * gh.2)⁻¹, q.1) = q.2.2 := by
      have h := cellIncidencePoint_thirdFlag c
      change flagTransport n ((cellIncidenceParameters c).2⁻¹, cellFlag u c.first) =
        cellFlag w c.third at h
      rwa [hparameters, hfirst, hthird] at h
    refine ⟨⟨c.first, hfirst⟩, ⟨c.second, hsecond⟩, ⟨c.third, hthird⟩, ?_⟩
    apply Prod.ext
    · have h := congrArg (fun P => flagTransport n (gh.1, P)) h₂
      simpa only [translatedFlagDiagonal, translatedFlagProduct, mul_inv_rev, inv_inv,
        flagTransport_mul, flagTransport_mul_inv] using h
    · have h := congrArg (fun P => flagTransport n (gh.2, P)) h₃
      simpa only [translatedFlagDiagonal, translatedFlagProduct, mul_inv_rev, inv_inv,
        flagTransport_mul, flagTransport_mul_inv] using h

end SchubertIntersections
