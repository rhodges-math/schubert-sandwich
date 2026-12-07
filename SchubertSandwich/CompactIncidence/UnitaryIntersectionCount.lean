import SchubertSandwich.CompactIncidence.IncidenceSpace
import SchubertSandwich.CompactIncidence.UnitaryHaar
import SchubertSandwich.CompactIncidence.UnitaryPolynomialNullity
import SchubertSandwich.SchubertIntersections.GenericIntersectionSpec

/-! # The transverse intersection count on unitary targets

The nonzero certificate for a fixed Schubert translate is avoided almost
everywhere on unitary pairs. On that polynomial open set the generic
algebraic count and its simple points in the three open cells apply.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties Schubert.FinPermutation SchubertIntersections MeasureTheory

/-- Haar-almost every unitary pair has the generic Schubert intersection count,
with each flag a simple point of the three translated open cells. -/
theorem unitaryIntersectionCount_spec (n : ℕ) (hn : 2 ≤ n)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v) :
    ∀ᵐ G : UnitaryPair n ∂unitaryPairHaar n,
      let σ := u.trans Fin.revPerm
      let τ := v.trans Fin.revPerm
      let ρ := Unitary.toUnits (schubertFirstFrame u)
      let gh := (Unitary.toUnits G.1, Unitary.toUnits G.2)
      (unitarySchubertIntersection u v w G).Finite ∧
      Nat.card (unitarySchubertIntersection u v w G) = schubertCoefficient u v w ∧
      ∀ P : unitarySchubertIntersection u v w G,
        (flagTransport n (ρ⁻¹, P.val) ∈ Set.range (cellFlag (R := ℂ) σ) ∧
          flagTransport n (gh.1⁻¹, P.val) ∈ Set.range (cellFlag (R := ℂ) τ) ∧
          flagTransport n (gh.2⁻¹, P.val) ∈ Set.range (cellFlag (R := ℂ) w)) ∧
        ∃! c : CellIncidenceCoordinates σ τ w,
          (cellIncidencePoint c).val =
            (flagTransport n (ρ⁻¹, P.val), (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) ∧
          PolynomialSystems.IsSimpleRoot
            (incidenceFiberSystem σ τ w (balanced_schubertCell_lengths u v w hb)
              (ρ⁻¹ * gh.1, ρ⁻¹ * gh.2)) (cellIncidenceAffineCoordinates c) := by
  let ρ := Unitary.toUnits (schubertFirstFrame u)
  obtain ⟨p, hp, _, hgood⟩ := intersectionCount_spec n hn u v w hb ρ
  have hnpos : 0 < n := by omega
  filter_upwards [ae_unitaryPair_polynomial_ne hnpos (unitaryPairHaar n) hp] with G hG
  let gh := (Unitary.toUnits G.1, Unitary.toUnits G.2)
  have hentries : AnalyticNullSets.matrixPairEntries (G.1.val, G.2.val) =
      SchubertIntersections.matrixPairEntries (gh.1.val, gh.2.val) := by
    funext i
    cases i <;> rfl
  have heval : MvPolynomial.aeval
      (SchubertIntersections.matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0 := by
    rw [MvPolynomial.aeval_eq_eval, ← hentries]
    exact hG
  have h := hgood gh heval
  refine ⟨h.1, h.2.1, fun P => ⟨(h.2.2 P).1, ?_⟩⟩
  obtain ⟨c, hc, _⟩ := (h.2.2 P).2
  refine ⟨c, ⟨hc.1, hc.2.1⟩, ?_⟩
  intro c' hc'
  exact cellIncidencePoint_injective (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
    (Subtype.ext (hc'.1.trans hc.1.symm))

end CompactIncidence
