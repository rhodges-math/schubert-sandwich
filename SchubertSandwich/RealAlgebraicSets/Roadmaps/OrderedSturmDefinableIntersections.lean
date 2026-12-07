import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableSets

/-! # Intersections of parameterized polynomial descriptions -/
namespace PolynomialSystems.PolynomiallyDefinableSet

open Set

variable {K : Type*} [Field K] [LinearOrder K] {d : ℕ}

/-- Conjoin two formulas on the same point, retaining their two parameter blocks. -/
noncomputable def inter (A B : PolynomiallyDefinableSet K d) : PolynomiallyDefinableSet K d :=
  let p := A.parameterCount
  let q := B.parameterCount
  let point := prependedIndex (p + q) d
  let old := originalIndex (p + q) d
  ⟨p + q, Fin.append A.parameters B.parameters,
    .conj (A.formula.rename (prependVector (old ∘ Fin.castAdd q) d point))
      (B.formula.rename (prependVector (old ∘ Fin.natAdd p) d point))⟩

/-- The joined formula defines the intersection. -/
theorem mem_inter_iff (A B : PolynomiallyDefinableSet K d) (z : Fin d → K) :
    z ∈ (A.inter B).points ↔ z ∈ A.points ∧ z ∈ B.points := by
  let p := A.parameterCount
  let q := B.parameterCount
  let point := prependedIndex (p + q) d
  let old := originalIndex (p + q) d
  let params : Fin (p + q) → K := Fin.append A.parameters B.parameters
  let u := prependVector params d z
  let lp : Fin p → Fin (p + q + d) := old ∘ Fin.castAdd q
  let rp : Fin q → Fin (p + q + d) := old ∘ Fin.natAdd p
  have hleft : u ∘ lp = A.parameters := by
    funext i
    change prependVector params d z (originalIndex (p + q) d (Fin.castAdd q i)) = _
    rw [prependVector_originalIndex]
    simp [params, q]
  have hright : u ∘ rp = B.parameters := by
    funext i
    change prependVector params d z (originalIndex (p + q) d (Fin.natAdd p i)) = _
    rw [prependVector_originalIndex]
    simp [params, p]
  have hpoint : u ∘ point = z := by funext i; exact prependVector_prependedIndex _ _ _ _
  change (A.formula.rename (prependVector lp d point)).holds u ∧
    (B.formula.rename (prependVector rp d point)).holds u ↔ _
  rw [OrderedPolynomialFormula.rename_holds, OrderedPolynomialFormula.rename_holds]
  rw [← prependVector_comp, hleft, hpoint, ← prependVector_comp, hright, hpoint]
  rfl

end PolynomialSystems.PolynomiallyDefinableSet
