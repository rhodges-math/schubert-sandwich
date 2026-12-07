import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableSets
import SchubertSandwich.RealAlgebraicSets.Roadmaps.StandardPartNeighborhoods
import Mathlib.Tactic.Linarith

/-! # Definability of the radii of boxes meeting a set -/
namespace PolynomialSystems

open Set MvPolynomial

namespace PolynomialSignTree

/-- Join a list of sign tests by conjunction. -/
def conjoin {n : ℕ} : List (PolynomialSignTree n) → PolynomialSignTree n
  | [] => .truth true
  | f :: rest => .conj f (conjoin rest)

/-- A finite conjunction holds exactly when all its members do. -/
theorem holds_conjoin {K : Type*} [Field K] [LinearOrder K]
    {n : ℕ} (x : Fin n → K) (fs : List (PolynomialSignTree n)) :
    (conjoin fs).holds x ↔ ∀ f ∈ fs, f.holds x := by
  induction fs with
  | nil => simp [conjoin, holds]
  | cons f fs ih => simp [conjoin, holds, ih]

end PolynomialSignTree

/-- Polynomial tests for a vector to lie in the open coordinate box. -/
noncomputable def boxTests {n d : ℕ} (r : Fin n) (point center : Fin d → Fin n) :
    PolynomialSignTree n :=
  .conjoin (List.ofFn fun i =>
    .conj (.test .gt (X r + (X (point i) - X (center i))))
      (.test .gt (X r - (X (point i) - X (center i)))))

/-- The box tests have the same meaning as the coordinate inequalities. -/
theorem boxTests_holds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n d : ℕ} (r : Fin n) (point center : Fin d → Fin n) (x : Fin n → K) :
    (boxTests r point center).holds x ↔ ∀ i, |x (point i) - x (center i)| < x r := by
  rw [boxTests, PolynomialSignTree.holds_conjoin]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, PolynomialSignTree.holds,
    signTestInField, eval₂_add, eval₂_subtraction, eval₂_X, abs_lt]
  constructor
  · intro h i
    obtain ⟨ha, hb⟩ := h i
    exact ⟨by linarith, by linarith⟩
  · intro h i
    obtain ⟨ha, hb⟩ := h i
    exact ⟨by linarith, by linarith⟩

namespace PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] {d : ℕ}

private def radiusParameterIndex (p d : ℕ) : Fin p → Fin ((p + d + 1) + d) :=
  fun i => originalIndex (p + d + 1) d ((Fin.castAdd d i).succ)

private def radiusCenterIndex (p d : ℕ) : Fin d → Fin ((p + d + 1) + d) :=
  fun i => originalIndex (p + d + 1) d ((Fin.natAdd p i).succ)

private noncomputable def radiusFormula (S : PolynomiallyDefinableSet K d) :
    OrderedPolynomialFormula (S.parameterCount + d + 1) :=
  let p := S.parameterCount
  let n := p + d + 1
  let r := originalIndex n d 0
  let x := prependedIndex n d
  .conj (.quantifierFree (.test .gt (X 0)))
    (.existsBlock d (.conj
      (S.formula.rename (prependVector (radiusParameterIndex p d) d x))
      (.quantifierFree (boxTests r x (radiusCenterIndex p d)))))

/-- The unary formula for positive box radii meeting a set. -/
noncomputable def radiusQuery (S : PolynomiallyDefinableSet K d) (center : Fin d → K) :
    PolynomiallyDefinableSet K 1 :=
  ⟨S.parameterCount + d, Fin.append S.parameters center, S.radiusFormula⟩

omit [LinearOrder K] in
/-- Extending a radius query is the same as extending its set and center. -/
theorem mapParameters_radiusQuery {L : Type*} [Field L] (f : K →+* L)
    (S : PolynomiallyDefinableSet K d) (center : Fin d → K) :
    (S.radiusQuery center).mapParameters f = (S.mapParameters f).radiusQuery (f ∘ center) := by
  have hparams : f ∘ Fin.append S.parameters center =
      Fin.append (f ∘ S.parameters) (f ∘ center) := by
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp
  unfold radiusQuery mapParameters
  rw [hparams]
  rfl

/-- The radius formula represents intersection with the box. -/
theorem mem_radiusQuery_iff [IsStrictOrderedRing K]
    (S : PolynomiallyDefinableSet K d) (center : Fin d → K) (r : K) :
    r ∈ (S.radiusQuery center).scalars ↔
      0 < r ∧ ∃ z ∈ S.points, ∀ i, |z i - center i| < r := by
  let n := S.parameterCount + d + 1
  let old : Fin n → K := Fin.cons r (Fin.append S.parameters center)
  let pointIndex := prependedIndex n d
  let centerIndex := radiusCenterIndex S.parameterCount d
  let paramIndex := radiusParameterIndex S.parameterCount d
  let rIdx := originalIndex n d 0
  change signTestInField .gt (eval₂ (Int.castRingHom K) old (X 0)) ∧
    (OrderedPolynomialFormula.existsBlock d (.conj
      (S.formula.rename (prependVector paramIndex d pointIndex))
      (.quantifierFree (boxTests rIdx pointIndex centerIndex)))).holds old ↔ _
  rw [eval₂_X, OrderedPolynomialFormula.holds_existsBlock]
  change (0 < r ∧ ∃ z, _) ↔ _
  apply and_congr_right'
  apply exists_congr
  intro z
  let u := prependVector old d z
  have hp : u ∘ paramIndex = S.parameters := by
    funext i
    change prependVector old d z (originalIndex n d ((Fin.castAdd d i).succ)) = S.parameters i
    rw [prependVector_originalIndex]
    simp [old]
  have hx : u ∘ pointIndex = z := by
    funext i
    exact prependVector_prependedIndex old d z i
  have hc (i : Fin d) : u (centerIndex i) = center i := by
    change prependVector old d z (originalIndex n d ((Fin.natAdd S.parameterCount i).succ)) =
      center i
    rw [prependVector_originalIndex]
    simp [old]
  have hr : u rIdx = r := by simp [u, rIdx, old]
  have ha : u ∘ prependVector paramIndex d pointIndex = prependVector S.parameters d z := by
    rw [← prependVector_comp, hp, hx]
  change (S.formula.rename (prependVector paramIndex d pointIndex)).holds u ∧
      (boxTests rIdx pointIndex centerIndex).holds u ↔ _
  rw [OrderedPolynomialFormula.rename_holds, ha, boxTests_holds, hr]
  simp only [points, Set.mem_ofPred_eq, hc, show ∀ i, u (pointIndex i) = z i from congrFun hx]

/-- Intersect a set with a fixed open coordinate box. -/
noncomputable def restrictBox (S : PolynomiallyDefinableSet K d) (center : Fin d → K) (r : K) :
    PolynomiallyDefinableSet K d :=
  let p := S.parameterCount
  let n := p + d + 1
  let point := prependedIndex n d
  ⟨n, Fin.cons r (Fin.append S.parameters center),
    .conj (S.formula.rename (prependVector (radiusParameterIndex p d) d point))
      (.quantifierFree (boxTests (originalIndex n d 0) point (radiusCenterIndex p d)))⟩

/-- The restricted set is exactly the intersection with the open box. -/
theorem mem_restrictBox_iff [IsStrictOrderedRing K] (S : PolynomiallyDefinableSet K d)
    (center : Fin d → K) (r : K) (z : Fin d → K) :
    z ∈ (S.restrictBox center r).points ↔ z ∈ S.points ∧ ∀ i, |z i - center i| < r := by
  let p := S.parameterCount
  let n := p + d + 1
  let old : Fin n → K := Fin.cons r (Fin.append S.parameters center)
  let u := prependVector old d z
  let point := prependedIndex n d
  let oldParam := radiusParameterIndex p d
  have hp : u ∘ oldParam = S.parameters := by
    funext i
    change prependVector old d z (originalIndex n d (Fin.castAdd d i).succ) = S.parameters i
    rw [prependVector_originalIndex]
    simp [old]
  have hz : u ∘ point = z := by funext i; exact prependVector_prependedIndex _ _ _ _
  have hc (i : Fin d) : u (radiusCenterIndex p d i) = center i := by
    change prependVector old d z (originalIndex n d (Fin.natAdd p i).succ) = center i
    rw [prependVector_originalIndex]
    simp [old, p]
  have hr : u (originalIndex n d 0) = r := by simp [u, old]
  change (S.formula.rename (prependVector oldParam d point)).holds u ∧
    (boxTests (originalIndex n d 0) point (radiusCenterIndex p d)).holds u ↔ _
  rw [OrderedPolynomialFormula.rename_holds, ← prependVector_comp, hp, hz, boxTests_holds, hr]
  simp only [points, Set.mem_ofPred_eq, hc, show ∀ i, u (point i) = z i from congrFun hz]

omit [LinearOrder K] in
/-- Extending a box restriction extends both the set and the box. -/
theorem mapParameters_restrictBox {L : Type*} [Field L] (f : K →+* L)
    (S : PolynomiallyDefinableSet K d) (center : Fin d → K) (r : K) :
    (S.restrictBox center r).mapParameters f = (S.mapParameters f).restrictBox (f ∘ center)
      (f r) := by
  have he : f ∘ Fin.cons r (Fin.append S.parameters center) =
      (Fin.cons (f r) (Fin.append (f ∘ S.parameters) (f ∘ center)) : Fin (S.parameterCount + d +
        1) → L) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · refine Fin.addCases ?_ ?_ j <;> intro k <;> simp
  unfold restrictBox mapParameters
  rw [he]

/-- Every nonempty set of radii of boxes meeting a definable set has an infimum. -/
theorem radiusQuery_exists_isGLB [IsStrictOrderedRing K] [IsRealClosed K]
    (hK : RealAlgebraicSets.HasQuadraticFactors K) (S : PolynomiallyDefinableSet K d)
    (center : Fin d → K) (hne : (S.radiusQuery center).scalars.Nonempty) :
    ∃ l, IsGLB (S.radiusQuery center).scalars l :=
  scalars_exists_isGLB hK _ hne ⟨0, fun r hr => ((mem_radiusQuery_iff S center r).mp hr).1.le⟩

end PolynomiallyDefinableSet

end PolynomialSystems
