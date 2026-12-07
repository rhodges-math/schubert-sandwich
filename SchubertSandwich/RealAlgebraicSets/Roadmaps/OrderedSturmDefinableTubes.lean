import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableRadii

/-! # Definable coordinate neighborhoods of a set -/
namespace PolynomialSystems.PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] {d : ℕ}

private def tubeIndex (p d : ℕ) : Fin (p + d + 1) → Fin (p + 1 + d) :=
  let radius := originalIndex (p + 1) d 0
  let parameters := originalIndex (p + 1) d ∘ Fin.succ
  let center := prependedIndex (p + 1) d
  Fin.cons radius (Fin.addCases parameters center)

/-- The open coordinate neighborhood of a set at the given radius. -/
noncomputable def boxNeighborhood (S : PolynomiallyDefinableSet K d) (r : K) :
    PolynomiallyDefinableSet K d :=
  ⟨S.parameterCount + 1, Fin.cons r S.parameters,
    (S.radiusQuery (fun _ => 0)).formula.rename (tubeIndex S.parameterCount d)⟩

/-- A point lies in the neighborhood exactly when its box meets the set. -/
theorem mem_boxNeighborhood_iff [IsStrictOrderedRing K]
    (S : PolynomiallyDefinableSet K d) (r : K) (z : Fin d → K) :
    z ∈ (S.boxNeighborhood r).points ↔ 0 < r ∧ ∃ x ∈ S.points, ∀ i, |x i - z i| < r := by
  let p := S.parameterCount
  let env : Fin (p + 1 + d) → K := prependVector (Fin.cons r S.parameters) d z
  have he : env ∘ tubeIndex p d = Fin.cons r (Fin.append S.parameters z) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change prependVector (Fin.cons r S.parameters) d z (originalIndex (p + 1) d 0) = r
      rw [prependVector_originalIndex, Fin.cons_zero]
    · refine Fin.addCases ?_ ?_ j
      · intro k
        simp only [Function.comp_apply, tubeIndex, Fin.cons_succ, Fin.addCases_left]
        change prependVector (Fin.cons r S.parameters) d z (originalIndex (p + 1) d k.succ) =
          Fin.append S.parameters z (Fin.castAdd d k)
        rw [prependVector_originalIndex, Fin.cons_succ, Fin.append_left]
      · intro k
        simp only [Function.comp_apply, tubeIndex, Fin.cons_succ, Fin.addCases_right]
        change prependVector (Fin.cons r S.parameters) d z (prependedIndex (p + 1) d k) =
          Fin.append S.parameters z (Fin.natAdd p k)
        rw [prependVector_prependedIndex, Fin.append_right]
  let body : OrderedPolynomialFormula (p + d + 1) := (S.radiusQuery (fun _ => 0)).formula
  change (body.rename (tubeIndex p d)).holds env ↔ _
  rw [OrderedPolynomialFormula.rename_holds, he]
  exact S.mem_radiusQuery_iff z r

end PolynomialSystems.PolynomiallyDefinableSet
