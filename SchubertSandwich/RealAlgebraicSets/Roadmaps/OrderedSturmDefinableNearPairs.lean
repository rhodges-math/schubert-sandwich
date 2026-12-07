import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableRadii

/-! # Proximity of pairs from two definable sets -/
namespace PolynomialSystems.PolynomiallyDefinableSet

open Set

variable {K : Type*} [Field K] [LinearOrder K] {d : ℕ}

private def leftPointIndex (n d : ℕ) : Fin d → Fin (n + d + d) :=
  prependedIndex (n + d) d

private def rightPointIndex (n d : ℕ) : Fin d → Fin (n + d + d) :=
  originalIndex (n + d) d ∘ prependedIndex n d

private def oldPairIndex (n d : ℕ) : Fin n → Fin (n + d + d) :=
  originalIndex (n + d) d ∘ originalIndex n d

private noncomputable def nearPairFormula (A B : PolynomiallyDefinableSet K d) :
    OrderedPolynomialFormula (A.parameterCount + B.parameterCount + 1) :=
  let p := A.parameterCount
  let q := B.parameterCount
  let n := p + q + 1
  let a := leftPointIndex n d
  let b := rightPointIndex n d
  let old := oldPairIndex n d
  let left := A.formula.rename (prependVector (old ∘ Fin.succ ∘ Fin.castAdd q) d a)
  let right := B.formula.rename (prependVector (old ∘ Fin.succ ∘ Fin.natAdd p) d b)
  .existsBlock d (.existsBlock d (.conj left (.conj right (.quantifierFree (boxTests (old 0)
    b a)))))

/-- Radii for which the two sets have a pair of points within that coordinate distance. -/
noncomputable def nearPairRadii (A B : PolynomiallyDefinableSet K d) :
    PolynomiallyDefinableSet K 1 :=
  ⟨A.parameterCount + B.parameterCount, Fin.append A.parameters B.parameters, nearPairFormula A B⟩

/-- The formula for pair proximity agrees with the coordinate condition. -/
theorem mem_nearPairRadii_iff [IsStrictOrderedRing K]
    (A B : PolynomiallyDefinableSet K d) (r : K) :
    r ∈ (nearPairRadii A B).scalars ↔ ∃ b ∈ B.points, ∃ a ∈ A.points,
      ∀ i, |b i - a i| < r := by
  let p := A.parameterCount
  let q := B.parameterCount
  let n := p + q + 1
  let old : Fin n → K := Fin.cons r (Fin.append A.parameters B.parameters)
  let aIdx := leftPointIndex n d
  let bIdx := rightPointIndex n d
  let oldIdx := oldPairIndex n d
  let pIdx : Fin p → Fin (n + d + d) := oldIdx ∘ Fin.succ ∘ Fin.castAdd q
  let qIdx : Fin q → Fin (n + d + d) := oldIdx ∘ Fin.succ ∘ Fin.natAdd p
  let body : OrderedPolynomialFormula (n + d + d) :=
    .conj (A.formula.rename (prependVector pIdx d aIdx))
    (.conj (B.formula.rename (prependVector qIdx d bIdx)) (.quantifierFree (boxTests (oldIdx 0)
      bIdx aIdx)))
  have hbody (a b : Fin d → K) :
      body.holds (prependVector (prependVector old d b) d a) ↔
        a ∈ A.points ∧ b ∈ B.points ∧ ∀ i, |b i - a i| < r := by
    let u := prependVector (prependVector old d b) d a
    have hOld (i : Fin n) : u (oldIdx i) = old i := by
      change (prependVector (prependVector old d b) d a)
        (originalIndex (n + d) d (originalIndex n d i)) = _
      rw [prependVector_originalIndex, prependVector_originalIndex]
    have hA : u ∘ aIdx = a := by funext i; exact prependVector_prependedIndex _ _ _ _
    have hB : u ∘ bIdx = b := by
      funext i
      change (prependVector (prependVector old d b) d a)
        (originalIndex (n + d) d (prependedIndex n d i)) = _
      rw [prependVector_originalIndex, prependVector_prependedIndex]
    have hp : u ∘ pIdx = A.parameters := by
      funext i
      change u (oldIdx ((Fin.castAdd q i).succ)) = _
      rw [hOld]
      simp [old, p, q]
    have hq : u ∘ qIdx = B.parameters := by
      funext i
      change u (oldIdx ((Fin.natAdd p i).succ)) = _
      rw [hOld]
      simp [old, p]
    change (A.formula.rename _).holds u ∧ (B.formula.rename _).holds u ∧
        (boxTests (oldIdx 0) bIdx aIdx).holds u ↔ _
    rw [OrderedPolynomialFormula.rename_holds, OrderedPolynomialFormula.rename_holds,
      boxTests_holds]
    rw [← prependVector_comp, hp, hA, ← prependVector_comp, hq, hB, hOld]
    simp only [points, Set.mem_ofPred_eq, show ∀ i, u (aIdx i) = a i from congrFun hA,
      show ∀ i, u (bIdx i) = b i from congrFun hB, show old 0 = r from rfl]
  change (OrderedPolynomialFormula.existsBlock d (.existsBlock d body)).holds old ↔ _
  simp only [OrderedPolynomialFormula.holds_existsBlock, hbody]
  constructor
  · rintro ⟨b, a, ha, hb, hBox⟩
    exact ⟨b, hb, a, ha, hBox⟩
  · rintro ⟨b, hb, a, ha, hBox⟩
    exact ⟨b, a, ha, hb, hBox⟩

omit [LinearOrder K] in
/-- Extending the pair-proximity formula extends both of its input sets. -/
theorem mapParameters_nearPairRadii {L : Type*} [Field L] (f : K →+* L)
    (A B : PolynomiallyDefinableSet K d) :
    (nearPairRadii A B).mapParameters f = nearPairRadii (A.mapParameters f)
      (B.mapParameters f) := by
  have he : f ∘ Fin.append A.parameters B.parameters =
      Fin.append (f ∘ A.parameters) (f ∘ B.parameters) := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  unfold nearPairRadii mapParameters
  rw [he]
  rfl

end PolynomialSystems.PolynomiallyDefinableSet
