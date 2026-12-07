import SchubertSandwich.SchubertIntersections.TwoMapTransversality
import SchubertSandwich.SchubertIntersections.BalancedIncidenceFibers

/-! # Generic intersections as a concrete two-map fiber product

The general-linear product action is transitive on the square flag variety.
The diagonal/product cell incidence has unique affine coordinates. A common
principal polynomial open excludes all boundary images and the critical
projection, so its finite fibers consist of simple points. Their count is the
generic intersection coefficient for every fixed first frame.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation
open scoped Classical

/-- The full diagonal/product generic-intersection assertion with open-cell,
simple-root, boundary-avoidance and frame-independent coefficient-count clauses. -/
theorem genericIntersection_spec :
  (∀ (n : ℕ), 2 ≤ n → ∀ P Q : CoordinateFlag ℂ n × CoordinateFlag ℂ n,
    ∃ gh, translatedFlagProduct gh P = Q) ∧
  ∀ (n : ℕ), 2 ≤ n → ∀ (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ),
    ∃ p : MvPolynomial (MatrixPairIndex n) ℂ, p ≠ 0 ∧
      (polynomialParameterOpen p).Nonempty ∧
      ∀ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
        MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0 →
        let σ := u.trans Fin.revPerm
        let τ := v.trans Fin.revPerm
        (framedSchubertIntersectionSet σ τ w ρ gh).Finite ∧
        Nat.card (framedSchubertIntersectionSet σ τ w ρ gh) = schubertCoefficient u v w ∧
        (diagonalProductFiber (schubertSet σ) (schubertSet τ) (schubertSet w) ρ gh).Finite ∧
        Nat.card (diagonalProductFiber (schubertSet σ) (schubertSet τ)
          (schubertSet w) ρ gh) = schubertCoefficient u v w ∧
        diagonalProductFiber (schubertBoundarySet σ) (schubertSet τ)
          (schubertSet w) ρ gh = ∅ ∧
        diagonalProductFiber (schubertSet σ) (schubertBoundarySet τ)
          (schubertSet w) ρ gh = ∅ ∧
        diagonalProductFiber (schubertSet σ) (schubertSet τ)
          (schubertBoundarySet w) ρ gh = ∅ ∧
        ∀ P : framedSchubertIntersectionSet σ τ w ρ gh,
          (flagTransport n (ρ⁻¹, P.val) ∈ Set.range (cellFlag (R := ℂ) σ) ∧
            flagTransport n (gh.1⁻¹, P.val) ∈ Set.range (cellFlag (R := ℂ) τ) ∧
            flagTransport n (gh.2⁻¹, P.val) ∈ Set.range (cellFlag (R := ℂ) w)) ∧
          ∃! c : CellIncidenceCoordinates σ τ w,
            (cellIncidencePoint c).val =
              (flagTransport n (ρ⁻¹, P.val), (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) ∧
            PolynomialSystems.IsSimpleRoot
              (incidenceFiberSystem σ τ w (balanced_schubertCell_lengths u v w hb)
                (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) (cellIncidenceAffineCoordinates c) ∧
            MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
              (incidenceJacobianPolynomial σ τ w (balanced_schubertCell_lengths u v w hb)) ≠ 0 := by
  constructor
  · intro n _ P Q
    exact translatedFlagProduct_transitive P Q
  intro n _ u v w hb ρ
  obtain ⟨p, hp, hnonempty, hspec⟩ := twoMapTransversality (u.trans Fin.revPerm)
    (v.trans Fin.revPerm) w (balanced_schubertCell_lengths u v w hb) ρ
  refine ⟨p, hp, hnonempty, ?_⟩
  intro gh hgh
  obtain ⟨hgood, hfinite, hb₁, hb₂, hb₃, hcoords⟩ := hspec gh hgh
  let e := schubertDiagonalProductEquiv (u.trans Fin.revPerm) (v.trans Fin.revPerm) w ρ gh
  have : Finite (diagonalProductFiber (schubertSet (u.trans Fin.revPerm))
      (schubertSet (v.trans Fin.revPerm)) (schubertSet w) ρ gh) := hfinite.to_subtype
  have : Finite (framedSchubertIntersectionSet (u.trans Fin.revPerm)
      (v.trans Fin.revPerm) w ρ gh) := Finite.of_surjective e e.surjective
  have hcard : Nat.card (framedSchubertIntersectionSet (u.trans Fin.revPerm)
      (v.trans Fin.revPerm) w ρ gh) = schubertCoefficient u v w := by
    rw [card_framedSchubertIntersectionSet, schubertCoefficient_of_balanced u v w hb]
    exact schubertIntersectionSet.card_generic (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
      (balanced_schubertCell_lengths u v w hb) (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2) hgood
  refine ⟨Set.toFinite _, hcard, hfinite, (Nat.card_congr e).trans hcard,
    hb₁, hb₂, hb₃, ?_⟩
  intro P
  obtain ⟨c, hc, _⟩ := hcoords (e.symm P)
  have hpoint : (cellIncidencePoint c).val =
      (flagTransport n (ρ⁻¹, P.val), (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) := hc.1
  refine ⟨framedFlag_mem_cells_of_coordinates _ _ _ ρ gh P.val c hpoint,
    c, ⟨hpoint, hc.2.2.2.1, hc.2.2.2.2⟩, ?_⟩
  intro d hd
  exact cellIncidencePoint_injective (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
    (Subtype.ext (hd.1.trans hpoint.symm))

/-- For every fixed first frame, the generic triple intersection is finite and
simple in the three open cells, with the same coefficient count for every frame. -/
theorem intersectionCount_spec :
  ∀ (n : ℕ), 2 ≤ n → ∀ (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (ρ : Matrix.GeneralLinearGroup (Fin n) ℂ),
    ∃ p : MvPolynomial (MatrixPairIndex n) ℂ, p ≠ 0 ∧
      (polynomialParameterOpen p).Nonempty ∧
      ∀ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
        MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0 →
        let σ := u.trans Fin.revPerm
        let τ := v.trans Fin.revPerm
        (framedSchubertIntersectionSet σ τ w ρ gh).Finite ∧
        Nat.card (framedSchubertIntersectionSet σ τ w ρ gh) = schubertCoefficient u v w ∧
        ∀ P : framedSchubertIntersectionSet σ τ w ρ gh,
          (flagTransport n (ρ⁻¹, P.val) ∈ Set.range (cellFlag (R := ℂ) σ) ∧
            flagTransport n (gh.1⁻¹, P.val) ∈ Set.range (cellFlag (R := ℂ) τ) ∧
            flagTransport n (gh.2⁻¹, P.val) ∈ Set.range (cellFlag (R := ℂ) w)) ∧
          ∃! c : CellIncidenceCoordinates σ τ w,
            (cellIncidencePoint c).val =
              (flagTransport n (ρ⁻¹, P.val), (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) ∧
            PolynomialSystems.IsSimpleRoot
              (incidenceFiberSystem σ τ w (balanced_schubertCell_lengths u v w hb)
                (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) (cellIncidenceAffineCoordinates c) ∧
            MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
              (incidenceJacobianPolynomial σ τ w (balanced_schubertCell_lengths u v w hb)) ≠ 0 := by
  intro n hn u v w hb ρ
  obtain ⟨p, hp, hnonempty, hspec⟩ := genericIntersection_spec.2 n hn u v w hb ρ
  refine ⟨p, hp, hnonempty, ?_⟩
  intro gh hgh
  have h := hspec gh hgh
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.2.2⟩

end SchubertIntersections
