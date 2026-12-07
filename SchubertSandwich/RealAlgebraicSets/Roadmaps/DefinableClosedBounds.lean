import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRootOrdinalFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableStandardParts

/-! # First-order boundedness and closedness of polynomial descriptions -/

namespace PolynomialSystems.OrderedPolynomialFormula

open MvPolynomial RealAlgebraicSets

variable {p d : ℕ}

private def oneInsert (p d : ℕ) : Fin (p + d) → Fin (p + 1 + d) :=
  prependVector (originalIndex (p + 1) d ∘ Fin.succ) d (prependedIndex (p + 1) d)

private theorem prependVector_cons_comp_oneInsert {A : Type*} (c : Fin p → A)
    (r : A) (x : Fin d → A) :
    prependVector (Fin.cons r c) d x ∘ oneInsert p d = prependVector c d x := by
  rw [oneInsert, ← prependVector_comp]
  congr 1
  · funext i
    change prependVector (Fin.cons r c) d x (originalIndex (p + 1) d i.succ) = c i
    exact prependVector_originalIndex _ _ _ _
  · funext i
    exact prependVector_prependedIndex _ _ _ _

/-- There is a common positive bound on the absolute values of the coordinates. -/
noncomputable def boxBounded (f : OrderedPolynomialFormula (p + d)) : OrderedPolynomialFormula p :=
  let r := originalIndex (p + 1) d 0
  let x := prependedIndex (p + 1) d
  let bounds := allFin d fun i => .quantifierFree
    (.conj (.test .gt (X r - X (x i))) (.test .gt (X r + X (x i))))
  .exists' (.conj (.quantifierFree (.test .gt (X 0)))
    (.forallBlock d (.disj (.neg (f.rename (oneInsert p d))) bounds)))

/-- The boundedness formula is exactly the uniform coordinate bound. -/
theorem holds_boxBounded {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : OrderedPolynomialFormula (p + d)) (c : Fin p → K) :
    f.boxBounded.holds c ↔ ∃ r > 0, ∀ x : Fin d → K, f.holds (prependVector c d x) →
      ∀ i, |x i| < r := by
  unfold boxBounded
  simp only [holds, PolynomialSignTree.holds, signTestInField, eval₂_X, Fin.cons_zero,
    holds_forallBlock, rename_holds, prependVector_cons_comp_oneInsert, holds_allFin,
    eval₂_subtraction, eval₂_add, prependVector_originalIndex, prependVector_prependedIndex]
  apply exists_congr
  intro r
  apply and_congr Iff.rfl
  apply forall_congr'
  intro x
  simp only [abs_lt]
  constructor
  · rintro (h | h) hx
    · exact (h hx).elim
    · intro i
      obtain ⟨h₁, h₂⟩ := h i
      exact ⟨by linarith, by linarith⟩
  · intro h
    by_cases hx : f.holds (prependVector c d x)
    · refine Or.inr fun i => ?_
      obtain ⟨h₁, h₂⟩ := h hx i
      exact ⟨by linarith, by linarith⟩
    · exact Or.inl hx

/-- Every coordinate-box limit of points described by the formula is described by it. -/
noncomputable def boxClosed (f : OrderedPolynomialFormula (p + d)) : OrderedPolynomialFormula p :=
  let n := p + d + 1
  let x := originalIndex n d ∘ Fin.succ ∘ prependedIndex p d
  let y := prependedIndex n d
  let r := originalIndex n d 0
  let param := originalIndex n d ∘ Fin.succ ∘ originalIndex p d
  let fy := f.rename (prependVector param d y)
  let near := .quantifierFree (boxTests r y x)
  .forallBlock d (.disj f (.exists' (.conj (.quantifierFree (.test .gt (X 0)))
    (.forallBlock d (.neg (.conj fy near))))))

/-- The closedness formula agrees with closure in the coordinate box topology. -/
theorem holds_boxClosed {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : OrderedPolynomialFormula (p + d)) (c : Fin p → K) :
    f.boxClosed.holds c ↔
      boxClosure {x | f.holds (prependVector c d x)} ⊆ {x | f.holds (prependVector c d x)} := by
  classical
  rw [boxClosed, holds_forallBlock]
  change (∀ x : Fin d → K, f.holds (prependVector c d x) ∨ ∃ r : K, _ ∧ _) ↔ _
  change _ ↔ ∀ x : Fin d → K, (∀ r > 0, ∃ y, f.holds (prependVector c d y) ∧
    ∀ i, |y i - x i| < r) → f.holds (prependVector c d x)
  apply forall_congr'
  intro x
  let a := prependVector c d x
  let env (r : K) (y : Fin d → K) := prependVector (Fin.cons r a) d y
  let n := p + d + 1
  let xIdx := originalIndex n d ∘ Fin.succ ∘ prependedIndex p d
  let yIdx := prependedIndex n d
  let rIdx := originalIndex n d 0
  let param := originalIndex n d ∘ Fin.succ ∘ originalIndex p d
  have hparam (r : K) (y : Fin d → K) : env r y ∘ param = c := by
    funext i
    change prependVector (Fin.cons r a) d y (originalIndex n d (Fin.succ (originalIndex p d i))) =
      c i
    rw [prependVector_originalIndex, Fin.cons_succ]
    exact prependVector_originalIndex _ _ _ _
  have hx (r : K) (y : Fin d → K) (i : Fin d) : env r y (xIdx i) = x i := by
    change prependVector (Fin.cons r a) d y (originalIndex n d (Fin.succ (prependedIndex p d i))) =
      x i
    rw [prependVector_originalIndex, Fin.cons_succ]
    exact prependVector_prependedIndex _ _ _ _
  have hy (r : K) (y : Fin d → K) : env r y ∘ yIdx = y := by
    funext i
    exact prependVector_prependedIndex _ _ _ _
  have hr (r : K) (y : Fin d → K) : env r y rIdx = r :=
    prependVector_originalIndex _ _ _ _
  have hf (r : K) (y : Fin d → K) :
      (f.rename (prependVector param d yIdx)).holds (env r y) ↔ f.holds (prependVector c d y) := by
    rw [rename_holds, ← prependVector_comp, hparam, hy]
  have hb (r : K) (y : Fin d → K) :
      (boxTests rIdx yIdx xIdx).holds (env r y) ↔ ∀ i, |y i - x i| < r := by
    rw [boxTests_holds, hr]
    simp only [hx, show ∀ i, env r y (yIdx i) = y i from congrFun (hy r y)]
  simp only [holds, PolynomialSignTree.holds, signTestInField, eval₂_X, Fin.cons_zero,
    holds_forallBlock]
  change (f.holds a ∨ ∃ r > 0, ∀ y : Fin d → K,
    ¬((f.rename (prependVector param d yIdx)).holds (env r y) ∧
      (boxTests rIdx yIdx xIdx).holds (env r y))) ↔ _
  simp only [hf, hb]
  constructor
  · rintro (h | ⟨r, hr, h⟩) hc
    · exact h
    · obtain ⟨y, hy⟩ := hc r hr
      exact (h y hy).elim
  · intro h
    by_cases hx' : f.holds a
    · exact Or.inl hx'
    · refine Or.inr ?_
      have hnone : ¬∀ r > (0 : K), ∃ y, f.holds (prependVector c d y) ∧
          ∀ i, |y i - x i| < r := mt h hx'
      simp only [not_forall] at hnone
      obtain ⟨r, hr', hnone⟩ := hnone
      exact ⟨r, hr', fun y hy' => hnone ⟨y, hy'⟩⟩

end PolynomialSystems.OrderedPolynomialFormula
