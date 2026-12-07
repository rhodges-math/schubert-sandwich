import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRootOrdinalFormula

/-! # Defining the number of distinct roots in a parameterized family -/

namespace PolynomialSystems.OrderedPolynomialFormula

variable {n : ℕ}

/-- Test whether exactly `r` scalars satisfy a formula in the first coordinate. -/
noncomputable def rootCount (root : OrderedPolynomialFormula (n + 1)) (r : ℕ) :
    OrderedPolynomialFormula n :=
  let old := originalIndex n r
  let entry := prependedIndex n r
  let existsRoots := allFin r fun i => root.rename (Fin.cons (entry i) old)
  let distinct := allFin r (fun i => allFin r (fun j =>
    if i = j then .quantifierFree (.truth true) else .neg (coordinateEq (entry i) (entry j))))
  let exhaust := .forall' (.disj (.neg (root.rename (Fin.cons 0 (Fin.succ ∘ old))))
    (anyFin r (fun i => coordinateEq (entry i).succ 0)))
  .existsBlock r (.conj distinct (.conj existsRoots exhaust))

/-- The root count formula gives a complete enumeration of the scalars. -/
theorem holds_rootCount {K : Type*} [Field K] [LinearOrder K]
    (root : OrderedPolynomialFormula (n + 1)) (r : ℕ) (x : Fin n → K) :
    (root.rootCount r).holds x ↔ ∃ a : Fin r → K, Function.Injective a ∧
      (∀ i, root.holds (Fin.cons (a i) x)) ∧
        ∀ t, root.holds (Fin.cons t x) → ∃ i, a i = t := by
  classical
  let old := originalIndex n r
  let entry := prependedIndex n r
  let env (a : Fin r → K) := prependVector x r a
  have hentry (a : Fin r → K) (i : Fin r) : env a (entry i) = a i :=
    prependVector_prependedIndex _ _ _ _
  have hprev (a : Fin r → K) (j : Fin n) : env a (old j) = x j :=
    prependVector_originalIndex _ _ _ _
  have hroot (a : Fin r → K) (i : Fin r) :
      env a ∘ Fin.cons (entry i) old = Fin.cons (a i) x := by
    funext j
    refine Fin.cases (hentry a i) (hprev a) j
  have htest (a : Fin r → K) (t : K) :
      Fin.cons t (env a) ∘ Fin.cons 0 (Fin.succ ∘ old) = Fin.cons t x := by
    funext j
    refine Fin.cases rfl (hprev a) j
  unfold rootCount
  rw [holds_existsBlock]
  apply exists_congr
  intro a
  change (allFin r _).holds (env a) ∧ (allFin r _).holds (env a) ∧
    (OrderedPolynomialFormula.forall' _).holds (env a) ↔ _
  apply and_congr
  · simp only [holds_allFin]
    constructor
    · intro h i j hij
      by_contra hne
      have hc := h i j
      rw [ite_eq_right hne, holds, holds_coordinateEq, hentry, hentry] at hc
      exact hc hij
    · intro h i j
      split
      · rfl
      · rename_i hne
        rw [holds, holds_coordinateEq, hentry, hentry]
        exact mt (h ·) hne
  · apply and_congr
    · simp only [holds_allFin, rename_holds]
      apply forall_congr'
      intro i
      change root.holds (env a ∘ Fin.cons (entry i) old) ↔ _
      rw [hroot]
    · simp only [holds, rename_holds, holds_anyFin, holds_coordinateEq, Fin.cons_zero,
        Fin.cons_succ]
      change (∀ t : K, ¬root.holds (Fin.cons t (env a) ∘ Fin.cons 0 (Fin.succ ∘ old)) ∨
        ∃ i, env a (entry i) = t) ↔ _
      simp only [htest, hentry]
      constructor
      · exact fun h t ht => (h t).resolve_left (fun hn => hn ht)
      · intro h t
        by_cases ht : root.holds (Fin.cons t x)
        · exact Or.inr (h t ht)
        · exact Or.inl ht

end PolynomialSystems.OrderedPolynomialFormula
