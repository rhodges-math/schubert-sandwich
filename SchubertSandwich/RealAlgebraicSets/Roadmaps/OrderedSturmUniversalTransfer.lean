import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmFormulaBlocks

/-! # Universal polynomial statements under ordered-field extension -/
namespace PolynomialSystems

/-- A polynomial statement valid at all parameter assignments over the old
field remains valid at all parameter assignments over its ordered extension. -/
theorem OrderedPolynomialFormula.forall_holds_along_embedding {K L : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    [Field L] [LinearOrder L] [IsStrictOrderedRing L] [IsRealClosed L]
    (hK : RealAlgebraicSets.HasQuadraticFactors K) (hL : RealAlgebraicSets.HasQuadraticFactors L)
    (f : K →+* L) (hf : StrictMono f) {n : ℕ} (body : OrderedPolynomialFormula n)
    (h : ∀ x : Fin n → K, body.holds x) : ∀ x : Fin n → L, body.holds x := by
  let index := prependedIndex 0 n
  let formula := body.rename index
  let sentence := OrderedPolynomialFormula.forallBlock (n := 0) n formula
  let noParams : Fin 0 → K := Fin.elim0
  have holds_sentence : sentence.holds noParams := by
    apply (OrderedPolynomialFormula.holds_forallBlock noParams n formula).mpr
    intro y
    apply (body.rename_holds index (prependVector noParams n y)).mpr
    have henv : prependVector noParams n y ∘ index = y := by
      funext i
      exact prependVector_prependedIndex _ _ _ _
    rw [henv]
    exact h y
  have holds_sentence' : sentence.holds (f ∘ noParams) :=
    (sentence.holds_along_embedding hK hL f hf noParams).mpr holds_sentence
  intro y
  have hy := (OrderedPolynomialFormula.holds_forallBlock (f ∘ noParams) n formula).mp
    holds_sentence' y
  have he := (body.rename_holds index (prependVector (f ∘ noParams) n y)).mp hy
  have henv : prependVector (f ∘ noParams) n y ∘ index = y := by
    funext i
    exact prependVector_prependedIndex _ _ _ _
  rwa [henv] at he

end PolynomialSystems
