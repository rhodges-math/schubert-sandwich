import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmFamilyLimits

/-! # A polynomial formula for the closure of a positive family at zero -/
namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private def limitClosureIndex (p d : ℕ) : Fin (p + d + 1 + 1) → Fin (p + d + 1 + 1) :=
  let old (i : Fin p) := (originalIndex p d i).succ.succ
  let point (i : Fin d) := (prependedIndex p d i).succ.succ
  Fin.cons 0 (Fin.cons (0 : Fin (p + d + 1)).succ (Fin.addCases old point))

private noncomputable def positiveRadiusTest (m : ℕ) : OrderedPolynomialFormula (m + 1) :=
  .quantifierFree (.test .gt (X 0))

omit [IsStrictOrderedRing K] in
private theorem positiveRadiusTest_holds {m : ℕ} (r : K) (rest : Fin m → K) :
    (positiveRadiusTest m).holds (Fin.cons r rest) ↔ 0 < r := by
  change 0 < eval₂ (Int.castRingHom K) (Fin.cons r rest) (X 0) ↔ _
  rw [eval₂_X, Fin.cons_zero]

/-- The formula for points in the closure of the positive fibers at parameter zero. -/
noncomputable def positiveFamilyClosureDescription {d : ℕ}
    (T : PolynomiallyDefinableSet K (d + 1)) : PolynomiallyDefinableSet K d :=
  let m := T.parameterCount + d
  let B := T.boxIncidence (fun _ => 0) 0
  let meets := B.someBelow.rename (limitClosureIndex T.parameterCount d)
  let smallParameter := OrderedPolynomialFormula.forall'
    (.disj (.neg (positiveRadiusTest (m + 1))) meets)
  let smallBox := OrderedPolynomialFormula.forall'
    (.disj (.neg (positiveRadiusTest m)) smallParameter)
  ⟨T.parameterCount, T.parameters, smallBox⟩

/-- The closure description defines exactly the old points approached
by positive fibers. -/
theorem positiveFamilyClosureDescription_points {d : ℕ}
    (T : PolynomiallyDefinableSet K (d + 1)) :
    (positiveFamilyClosureDescription T).points = positiveFamilyClosure T := by
  ext x
  let A := prependVector T.parameters d x
  let B := T.boxIncidence (fun _ => 0) 0
  let body : OrderedPolynomialFormula (T.parameterCount + d + 1 + 1) := B.someBelow
  change (∀ ε : K, ¬(positiveRadiusTest (T.parameterCount + d)).holds (Fin.cons ε A) ∨
    ∀ δ : K, ¬(positiveRadiusTest (T.parameterCount + d + 1)).holds (Fin.cons δ (Fin.cons ε A)) ∨
      (body.rename (limitClosureIndex T.parameterCount d)).holds (Fin.cons δ (Fin.cons ε A))) ↔
    ∀ ε : K, 0 < ε → ∀ δ : K, 0 < δ → ∃ t ∈ Ioo 0 δ,
      ∃ z ∈ (T.parameterFiber t).points, ∀ i, |z i - x i| < ε
  apply forall_congr'
  intro ε
  rw [positiveRadiusTest_holds]
  by_cases hε : 0 < ε
  · simp only [hε, not_true_eq_false, false_or, true_implies]
    apply forall_congr'
    intro δ
    rw [positiveRadiusTest_holds, OrderedPolynomialFormula.rename_holds]
    by_cases hδ : 0 < δ
    · simp only [hδ, not_true_eq_false, false_or, true_implies]
      have henv :
          Fin.cons δ (Fin.cons ε A) ∘ limitClosureIndex T.parameterCount d =
            Fin.cons δ (Fin.cons ε (Fin.append T.parameters x)) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [limitClosureIndex]
        · refine Fin.cases ?_ (fun k => ?_) j
          · simp [limitClosureIndex]
          · refine Fin.addCases ?_ ?_ k <;> intro j <;> simp [limitClosureIndex, A]
      rw [henv]
      change (T.boxIncidence x ε).someBelow.holds
        (Fin.cons δ (T.boxIncidence x ε).parameters) ↔ _
      rw [someBelow_holds]
      simp only [mem_boxIncidence_iff, hε, true_and]
    · simp [hδ]
  · simp [hε]

end RealAlgebraicSets
