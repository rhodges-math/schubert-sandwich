import SchubertSandwich.SchubertIntersections.FramedIntersections

/-! # The diagonal and product Schubert incidence maps

The diagonal of the fixed first translate meets the product of the other two
translates in a fiber product in the square of the flag variety. Taking its
common translated flag identifies that fiber with the ordinary triple
intersection for every parameter pair.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties

/-- The diagonal map of a first flag after the prescribed first translation. -/
def translatedFlagDiagonal {n : ℕ} (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (P : CoordinateFlag ℂ n) : CoordinateFlag ℂ n × CoordinateFlag ℂ n :=
  (flagTransport n (ρ, P), flagTransport n (ρ, P))

/-- The product map translating its two flag factors independently. -/
def translatedFlagProduct {n : ℕ}
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (Q : CoordinateFlag ℂ n × CoordinateFlag ℂ n) :
    CoordinateFlag ℂ n × CoordinateFlag ℂ n :=
  (flagTransport n (gh.1, Q.1), flagTransport n (gh.2, Q.2))

/-- The fiber product of the diagonal and product maps restricted to
three specified flag loci. -/
def diagonalProductFiber {n : ℕ} (A B C : Set (CoordinateFlag ℂ n))
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Set (CoordinateFlag ℂ n × (CoordinateFlag ℂ n × CoordinateFlag ℂ n)) :=
  {q | q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2 ∈ C ∧
    translatedFlagDiagonal ρ q.1 = translatedFlagProduct gh q.2}

/-- A diagonal/product fiber point determines its second flag by inverse translation. -/
theorem diagonalProduct_second {n : ℕ} {A B C : Set (CoordinateFlag ℂ n)}
    {ρ : Matrix.GeneralLinearGroup (Fin n) ℂ}
    {gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ}
    {q : CoordinateFlag ℂ n × (CoordinateFlag ℂ n × CoordinateFlag ℂ n)}
    (hq : q ∈ diagonalProductFiber A B C ρ gh) :
    flagTransport n ((ρ⁻¹ * gh.1)⁻¹, q.1) = q.2.1 := by
  have h := congrArg Prod.fst hq.2.2.2
  change flagTransport n (ρ, q.1) = flagTransport n (gh.1, q.2.1) at h
  simp only [mul_inv_rev, inv_inv, flagTransport_mul]
  rw [h, flagTransport_inv_mul]

/-- A diagonal/product fiber point determines its third flag by inverse translation. -/
theorem diagonalProduct_third {n : ℕ} {A B C : Set (CoordinateFlag ℂ n)}
    {ρ : Matrix.GeneralLinearGroup (Fin n) ℂ}
    {gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ}
    {q : CoordinateFlag ℂ n × (CoordinateFlag ℂ n × CoordinateFlag ℂ n)}
    (hq : q ∈ diagonalProductFiber A B C ρ gh) :
    flagTransport n ((ρ⁻¹ * gh.2)⁻¹, q.1) = q.2.2 := by
  have h := congrArg Prod.snd hq.2.2.2
  change flagTransport n (ρ, q.1) = flagTransport n (gh.2, q.2.2) at h
  simp only [mul_inv_rev, inv_inv, flagTransport_mul]
  rw [h, flagTransport_inv_mul]

/-- The diagonal/product fiber product is the triple Schubert intersection. -/
def schubertDiagonalProductEquiv {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    diagonalProductFiber (schubertSet u) (schubertSet v) (schubertSet w) ρ gh ≃
      framedSchubertIntersectionSet u v w ρ gh where
  toFun q := ⟨flagTransport n (ρ, q.val.1), by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [flagTransport_inv_mul] using q.property.1
    · have h := congrArg Prod.fst q.property.2.2.2
      change flagTransport n (ρ, q.val.1) = flagTransport n (gh.1, q.val.2.1) at h
      rw [h, flagTransport_inv_mul]
      exact q.property.2.1
    · have h := congrArg Prod.snd q.property.2.2.2
      change flagTransport n (ρ, q.val.1) = flagTransport n (gh.2, q.val.2.2) at h
      rw [h, flagTransport_inv_mul]
      exact q.property.2.2.1⟩
  invFun P := ⟨(flagTransport n (ρ⁻¹, P.val),
    flagTransport n (gh.1⁻¹, P.val), flagTransport n (gh.2⁻¹, P.val)),
    P.property.1, P.property.2.1, P.property.2.2, by
      simp only [translatedFlagDiagonal, translatedFlagProduct, flagTransport_mul_inv]⟩
  left_inv q := by
    apply Subtype.ext
    refine Prod.ext (flagTransport_inv_mul ρ q.val.1) (Prod.ext ?_ ?_)
    · have h := congrArg Prod.fst q.property.2.2.2
      change flagTransport n (ρ, q.val.1) = flagTransport n (gh.1, q.val.2.1) at h
      change flagTransport n (gh.1⁻¹, flagTransport n (ρ, q.val.1)) = q.val.2.1
      rw [h, flagTransport_inv_mul]
    · have h := congrArg Prod.snd q.property.2.2.2
      change flagTransport n (ρ, q.val.1) = flagTransport n (gh.2, q.val.2.2) at h
      change flagTransport n (gh.2⁻¹, flagTransport n (ρ, q.val.1)) = q.val.2.2
      rw [h, flagTransport_inv_mul]
  right_inv P := Subtype.ext (flagTransport_mul_inv ρ P.val)

/-- The independent general linear action is transitive on the square of the flag variety. -/
theorem translatedFlagProduct_transitive {n : ℕ}
    (P Q : CoordinateFlag ℂ n × CoordinateFlag ℂ n) :
    ∃ gh, translatedFlagProduct gh P = Q := by
  have hsingle (A B : CoordinateFlag ℂ n) :
      ∃ g : Matrix.GeneralLinearGroup (Fin n) ℂ, flagTransport n (g, A) = B := by
    obtain ⟨U, hU⟩ := (isOpenQuotientMap_matrixFlag_unitary n).surjective A
    obtain ⟨V, hV⟩ := (isOpenQuotientMap_matrixFlag_unitary n).surjective B
    let a := Unitary.toUnits U
    let b := Unitary.toUnits V
    refine ⟨b * a⁻¹, ?_⟩
    rw [← hU, ← hV]
    change (matrixFlag (a : Matrix (Fin n) (Fin n) ℂ)
      ((Matrix.isUnit_iff_isUnit_det _).mp a.isUnit)).transport _ =
        matrixFlag (b : Matrix (Fin n) (Fin n) ℂ)
          ((Matrix.isUnit_iff_isUnit_det _).mp b.isUnit)
    rw [matrixFlag_units_transport]
    simp only [mul_assoc, inv_mul_cancel, mul_one]
  obtain ⟨g, hg⟩ := hsingle P.1 Q.1
  obtain ⟨h, hh⟩ := hsingle P.2 Q.2
  exact ⟨(g, h), Prod.ext hg hh⟩

/-- The unique open-incidence coordinates place the three inverse-translated
flags in their open Schubert cells. -/
theorem framedFlag_mem_cells_of_coordinates {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (P : CoordinateFlag ℂ n) (c : CellIncidenceCoordinates u v w)
    (hc : (cellIncidencePoint c).val =
      (flagTransport n (ρ⁻¹, P), (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2))) :
    flagTransport n (ρ⁻¹, P) ∈ Set.range (cellFlag (R := ℂ) u) ∧
      flagTransport n (gh.1⁻¹, P) ∈ Set.range (cellFlag (R := ℂ) v) ∧
      flagTransport n (gh.2⁻¹, P) ∈ Set.range (cellFlag (R := ℂ) w) := by
  have h := (cellIncidencePoint c).property
  change (cellIncidencePoint c).val ∈ openCellIncidence u v w at h
  rw [hc] at h
  change flagTransport n (ρ⁻¹, P) ∈ Set.range (cellFlag (R := ℂ) u) ∧
    flagTransport n ((ρ⁻¹ * gh.1)⁻¹, flagTransport n (ρ⁻¹, P)) ∈
      Set.range (cellFlag (R := ℂ) v) ∧
    flagTransport n ((ρ⁻¹ * gh.2)⁻¹, flagTransport n (ρ⁻¹, P)) ∈
      Set.range (cellFlag (R := ℂ) w) at h
  simpa only [mul_inv_rev, inv_inv, flagTransport_mul, flagTransport_mul_inv] using h

/-- Avoiding the algebraic boundary-parameter locus makes all three
boundary replacements of the diagonal/product fiber empty. -/
theorem diagonalProduct_boundaries_empty {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hgood : (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2) ∉ boundaryParameters u v w) :
    diagonalProductFiber (schubertBoundarySet u) (schubertSet v) (schubertSet w) ρ gh = ∅ ∧
    diagonalProductFiber (schubertSet u) (schubertBoundarySet v) (schubertSet w) ρ gh = ∅ ∧
    diagonalProductFiber (schubertSet u) (schubertSet v) (schubertBoundarySet w) ρ gh = ∅ := by
  have hinc {A B C : Set (CoordinateFlag ℂ n)}
      {q : CoordinateFlag ℂ n × (CoordinateFlag ℂ n × CoordinateFlag ℂ n)}
      (hq : q ∈ diagonalProductFiber A B C ρ gh) :
      (q.1, (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) ∈ threeFlagIncidence A B C := by
    have h₂ := congrArg Prod.fst hq.2.2.2
    have h₃ := congrArg Prod.snd hq.2.2.2
    change flagTransport n (ρ, q.1) = flagTransport n (gh.1, q.2.1) at h₂
    change flagTransport n (ρ, q.1) = flagTransport n (gh.2, q.2.2) at h₃
    change q.1 ∈ A ∧ flagTransport n ((ρ⁻¹ * gh.1)⁻¹, q.1) ∈ B ∧
      flagTransport n ((ρ⁻¹ * gh.2)⁻¹, q.1) ∈ C
    simp only [mul_inv_rev, inv_inv, flagTransport_mul]
    refine ⟨hq.1, ?_, ?_⟩
    · rw [h₂, flagTransport_inv_mul]
      exact hq.2.1
    · rw [h₃, flagTransport_inv_mul]
      exact hq.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact hgood ((mem_boundaryParameters_iff u v w _).mpr (Or.inl ⟨q.1, hinc hq⟩))
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact hgood ((mem_boundaryParameters_iff u v w _).mpr (Or.inr (Or.inl ⟨q.1, hinc hq⟩)))
  · apply Set.eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact hgood ((mem_boundaryParameters_iff u v w _).mpr (Or.inr (Or.inr ⟨q.1, hinc hq⟩)))

end SchubertIntersections
