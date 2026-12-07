import SchubertSandwich.RealAlgebraicSets.Roadmaps.SublevelComponentFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.BoxClosureFormula

/-! # First-order local component statements -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems OrderedPolynomialFormula

universe u

variable {m n : ℕ}

private def inSecondPoint : Fin (m + n) → Fin (m + n + n) :=
  prependVector (originalIndex (m + n) n ∘ originalIndex m n) n (prependedIndex (m + n) n)

private theorem comp_inSecondPoint {K : Type u} (c : Fin m → K) (x y : Fin n → K) :
    prependVector (prependVector c n x) n y ∘ inSecondPoint = prependVector c n y := by
  rw [inSecondPoint, ← prependVector_comp]
  congr 1
  · funext i
    simp [Function.comp_apply]
  · funext i
    exact prependVector_prependedIndex _ _ _ _

/-- The points in the smaller fiber that share the upper component of
the fixed point. -/
noncomputable def lowerComponentTrace
    {upper : OrderedPolynomialFormula (m + n)}
    (U : UniformDefinableConnectedCover.{u} upper) (lower : OrderedPolynomialFormula (m + n)) :
    OrderedPolynomialFormula (m + n + n) :=
  (lower.rename inSecondPoint).conj U.componentFormula

/-- The trace formula describes membership in the smaller fiber and in
the designated component. -/
theorem holds_lowerComponentTrace {K : Type u} [Field K] [LinearOrder K]
    {upper : OrderedPolynomialFormula (m + n)}
    (U : UniformDefinableConnectedCover.{u} upper) (lower : OrderedPolynomialFormula (m + n))
    (c : Fin m → K) (x y : Fin n → K) :
    (lowerComponentTrace U lower).holds (prependVector (prependVector c n x) n y) ↔
      lower.holds (prependVector c n y) ∧
        U.componentFormula.holds (prependVector (prependVector c n x) n y) := by
  simp only [lowerComponentTrace, holds, rename_holds, comp_inSecondPoint]

/-- Within its own upper component, the marked point is approached by
points from the smaller fiber. -/
noncomputable def componentApproachFormula
    {upper : OrderedPolynomialFormula (m + n)}
    (U : UniformDefinableConnectedCover.{u} upper) (lower : OrderedPolynomialFormula (m + n)) :
    OrderedPolynomialFormula (m + n) :=
  (lowerComponentTrace U lower).boxClosureAt.rename (prependVector id n (prependedIndex m n))

/-- The approach formula is a closure statement with the component
held fixed. -/
theorem holds_componentApproachFormula {K : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]
    {upper : OrderedPolynomialFormula (m + n)}
    (U : UniformDefinableConnectedCover.{u} upper) (lower : OrderedPolynomialFormula (m + n))
    (c : Fin m → K) (x : Fin n → K) :
    (componentApproachFormula U lower).holds (prependVector c n x) ↔
      x ∈ boxClosure {y : Fin n → K | lower.holds (prependVector c n y) ∧
        U.componentFormula.holds (prependVector (prependVector c n x) n y)} := by
  rw [componentApproachFormula, rename_holds, ← prependVector_comp, Function.comp_id]
  have h : prependVector c n x ∘ prependedIndex m n = x :=
    funext fun i => prependVector_prependedIndex _ _ _ _
  rw [h, holds_boxClosureAt]
  have he : {y : Fin n → K | (lowerComponentTrace U lower).holds
      (prependVector (prependVector c n x) n y)} =
        {y : Fin n → K | lower.holds (prependVector c n y) ∧
          U.componentFormula.holds (prependVector (prependVector c n x) n y)} :=
    Set.ext fun y => holds_lowerComponentTrace U lower c x y
  rw [he]

/-- All points of the fiber in some neighborhood of the marked point
belong to one component of the fiber. -/
noncomputable def componentNeighborhoodFormula
    {lower : OrderedPolynomialFormula (m + n)}
    (L : UniformDefinableConnectedCover.{u} lower) : OrderedPolynomialFormula (m + n) :=
  let k := m + n + n + 1
  let old := originalIndex k n ∘ Fin.succ
  let xy := originalIndex (m + n) n
  let base := old ∘ xy ∘ originalIndex m n
  let x := old ∘ xy ∘ prependedIndex m n
  let y := old ∘ prependedIndex (m + n) n
  let z := prependedIndex k n
  let r := originalIndex k n 0
  let zIn := lower.rename (prependVector base n z)
  let yz := L.componentFormula.rename (prependVector (prependVector base n y) n z)
  let near := .quantifierFree (boxTests r z x)
  .existsBlock n (.conj (lower.rename inSecondPoint) (.exists' (.conj
    (.quantifierFree (.test .gt (X 0))) (.forallBlock n (.disj (.neg (.conj zIn near)) yz)))))

/-- The neighborhood formula gives a uniform local component of the
fiber, named by any point in that component. -/
theorem holds_componentNeighborhoodFormula {K : Type u} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]
    {lower : OrderedPolynomialFormula (m + n)}
    (L : UniformDefinableConnectedCover.{u} lower) (c : Fin m → K) (x : Fin n → K) :
    (componentNeighborhoodFormula L).holds (prependVector c n x) ↔
      ∃ y : Fin n → K, lower.holds (prependVector c n y) ∧ ∃ r : K, 0 < r ∧
        ∀ z : Fin n → K, lower.holds (prependVector c n z) →
          (∀ i, |z i - x i| < r) →
            L.componentFormula.holds (prependVector (prependVector c n y) n z) := by
  classical
  let k := m + n + n + 1
  let old := originalIndex k n ∘ Fin.succ
  let xy := originalIndex (m + n) n
  let base := old ∘ xy ∘ originalIndex m n
  let xIdx := old ∘ xy ∘ prependedIndex m n
  let yIdx := old ∘ prependedIndex (m + n) n
  let zIdx := prependedIndex k n
  let rIdx := originalIndex k n 0
  let a (y : Fin n → K) := prependVector (prependVector c n x) n y
  let env (y : Fin n → K) (r : K) (z : Fin n → K) := prependVector (Fin.cons r (a y)) n z
  have hbase (y : Fin n → K) (r : K) (z : Fin n → K) : env y r z ∘ base = c := by
    funext i
    simp [env, a, base, old, xy, k, Function.comp_apply]
  have hx (y : Fin n → K) (r : K) (z : Fin n → K) (i : Fin n) : env y r z (xIdx i) = x i := by
    simp [env, a, xIdx, old, xy, k, Function.comp_apply]
  have hy (y : Fin n → K) (r : K) (z : Fin n → K) : env y r z ∘ yIdx = y := by
    funext i
    simp [env, a, yIdx, old, k, Function.comp_apply]
  have hz (y : Fin n → K) (r : K) (z : Fin n → K) : env y r z ∘ zIdx = z :=
    funext fun i => prependVector_prependedIndex _ _ _ _
  have hr (y : Fin n → K) (r : K) (z : Fin n → K) : env y r z rIdx = r :=
    prependVector_originalIndex _ _ _ _
  have hb (y : Fin n → K) (r : K) (z : Fin n → K) :
      (boxTests rIdx zIdx xIdx).holds (env y r z) ↔ ∀ i, |z i - x i| < r := by
    rw [boxTests_holds, hr]
    simp only [hx, show ∀ i, env y r z (zIdx i) = z i from congrFun (hz y r z)]
  simp only [env, a, rIdx, xIdx, yIdx, zIdx, base, old, xy, k] at hbase hy hz hb
  unfold componentNeighborhoodFormula
  simp only [holds_existsBlock, holds, rename_holds, comp_inSecondPoint,
    PolynomialSignTree.holds, signTestInField, eval₂_X, Fin.cons_zero, holds_forallBlock,
    ← prependVector_comp, hbase, hy, hz, hb]
  apply exists_congr
  intro y
  refine and_congr Iff.rfl (exists_congr fun r => and_congr Iff.rfl (forall_congr' fun z => ?_))
  tauto

end RealAlgebraicSets
