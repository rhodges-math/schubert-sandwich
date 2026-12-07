import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Order.Compact
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableClosedBounds
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmUniversalTransfer
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RealClosed

/-! # Extrema of definable closed bounded sets -/

namespace PolynomialSystems.OrderedPolynomialFormula

open Set RealAlgebraicSets

variable {p d : ℕ}

private noncomputable def hasCoordinateMinimum (f : OrderedPolynomialFormula (p + d)) (i : Fin d) :
    OrderedPolynomialFormula p :=
  let n := p + d
  let base := originalIndex n d
  let old := base ∘ originalIndex p d
  let x := base ∘ prependedIndex p d
  let y := prependedIndex n d
  let fy := f.rename (prependVector old d y)
  .existsBlock d (.conj f (.forallBlock d (.disj (.neg fy) (.neg (coordinateLt (y i) (x i))))))

private theorem holds_hasCoordinateMinimum {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K]
    (f : OrderedPolynomialFormula (p + d)) (i : Fin d) (c : Fin p → K) :
    (f.hasCoordinateMinimum i).holds c ↔ ∃ x : Fin d → K,
      f.holds (prependVector c d x) ∧ ∀ y : Fin d → K, f.holds (prependVector c d y) → x i ≤
        y i := by
  classical
  let n := p + d
  let base := originalIndex n d
  let old := base ∘ originalIndex p d
  let xIdx := base ∘ prependedIndex p d
  let yIdx := prependedIndex n d
  let env (x y : Fin d → K) := prependVector (prependVector c d x) d y
  have hp (x y : Fin d → K) : env x y ∘ old = c := by
    funext j
    change prependVector (prependVector c d x) d y (base (originalIndex p d j)) = _
    rw [prependVector_originalIndex, prependVector_originalIndex]
  have hx (x y : Fin d → K) : env x y (xIdx i) = x i := by
    change prependVector (prependVector c d x) d y (base (prependedIndex p d i)) = _
    rw [prependVector_originalIndex, prependVector_prependedIndex]
  have hy (x y : Fin d → K) : env x y ∘ yIdx = y := by
    funext j
    exact prependVector_prependedIndex _ _ _ _
  unfold hasCoordinateMinimum
  simp only [holds_existsBlock, holds, holds_forallBlock, holds_coordinateLt, not_lt]
  apply exists_congr
  intro x
  apply and_congr Iff.rfl
  apply forall_congr'
  intro y
  change (¬(f.rename (prependVector old d yIdx)).holds (env x y) ∨
    env x y (xIdx i) ≤ env x y (yIdx i)) ↔ _
  rw [rename_holds, ← prependVector_comp, hp, hy, hx,
    show env x y (yIdx i) = y i from congrFun (hy x y) i]
  exact ⟨fun h hy' => h.resolve_left (fun hn => hn hy'),
    fun h => (Classical.em _).elim (fun hy' => Or.inr (h hy')) Or.inl⟩

private noncomputable def compactSetHasCoordinateMinimum
    (f : OrderedPolynomialFormula (p + d)) (i : Fin d) : OrderedPolynomialFormula p :=
  .disj (.neg (.conj (.existsBlock d f) (.conj f.boxBounded f.boxClosed)))
    (f.hasCoordinateMinimum i)

private theorem holds_compactSetHasCoordinateMinimum {K : Type*}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : OrderedPolynomialFormula (p + d)) (i : Fin d) (c : Fin p → K) :
    (f.compactSetHasCoordinateMinimum i).holds c ↔
      let S := {x | f.holds (prependVector c d x)}
      S.Nonempty ∧ (∃ r > 0, ∀ x ∈ S, ∀ j, |x j| < r) ∧ boxClosure S ⊆ S →
      ∃ x ∈ S, ∀ y ∈ S, x i ≤ y i := by
  classical
  simp only [compactSetHasCoordinateMinimum, holds, holds_existsBlock, holds_boxBounded,
    holds_boxClosed, holds_hasCoordinateMinimum, Set.Nonempty, Set.mem_ofPred_eq]
  exact ⟨fun h hs => h.resolve_left (fun hn => hn hs),
    fun h => (Classical.em _).elim (fun hs => Or.inr (h hs)) Or.inl⟩

private theorem boxClosure_real {S : Set (Fin d → ℝ)} : boxClosure S = closure S := by
  ext x
  rw [Metric.mem_closure_iff]
  change (∀ r > (0 : ℝ), ∃ y ∈ S, ∀ i, |y i - x i| < r) ↔ _
  refine forall_congr' fun r => imp_congr_right fun hr => ?_
  refine exists_congr fun y => and_congr Iff.rfl ?_
  rw [dist_comm, dist_pi_lt_iff hr]
  simp only [Real.dist_eq]

end PolynomialSystems.OrderedPolynomialFormula
