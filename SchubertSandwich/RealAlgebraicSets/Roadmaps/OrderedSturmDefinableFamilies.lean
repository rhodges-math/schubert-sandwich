import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableRadii

/-! # Definable fibers and their intersections with coordinate boxes -/
namespace PolynomialSystems.PolynomiallyDefinableSet

open MvPolynomial Set

variable {K : Type*} [Field K] [LinearOrder K] {d : ℕ}

private def fiberIndex (p d : ℕ) : Fin (p + d + 1) → Fin (p + 1 + d) :=
  let t := originalIndex (p + 1) d 0
  let point := prependedIndex (p + 1) d
  let parameters := originalIndex (p + 1) d ∘ Fin.succ
  Fin.cons t (prependVector parameters d point)

/-- Specialize the first free variable of a definable family. -/
noncomputable def parameterFiber (T : PolynomiallyDefinableSet K (d + 1)) (t : K) :
    PolynomiallyDefinableSet K d :=
  ⟨T.parameterCount + 1, Fin.cons t T.parameters, T.formula.rename (fiberIndex T.parameterCount d)⟩

/-- The fiber formula holds at the specified parameter and point. -/
theorem mem_parameterFiber_iff (T : PolynomiallyDefinableSet K (d + 1)) (t : K) (z : Fin d → K) :
    z ∈ (T.parameterFiber t).points ↔ T.formula.holds (Fin.cons t (prependVector T.parameters d z))
      := by
  let p := T.parameterCount
  let env : Fin (p + 1 + d) → K := prependVector (Fin.cons t T.parameters) d z
  let tIdx := originalIndex (p + 1) d 0
  let zIdx := prependedIndex (p + 1) d
  let pIdx := originalIndex (p + 1) d ∘ Fin.succ
  have ht : env tIdx = t := by
    change prependVector (Fin.cons t T.parameters) d z (originalIndex (p + 1) d 0) = t
    rw [prependVector_originalIndex, Fin.cons_zero]
  have hp : env ∘ pIdx = T.parameters := by
    funext i
    change prependVector (Fin.cons t T.parameters) d z (originalIndex (p + 1) d i.succ) =
      T.parameters i
    rw [prependVector_originalIndex, Fin.cons_succ]
  have hz : env ∘ zIdx = z := by
    funext i
    exact prependVector_prependedIndex _ _ _ _
  have he : env ∘ prependVector pIdx d zIdx = prependVector T.parameters d z := by
    rw [← prependVector_comp, hp, hz]
  have hargs : env ∘ fiberIndex p d = Fin.cons t (prependVector T.parameters d z) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [fiberIndex, tIdx] using ht
    · simpa [fiberIndex, pIdx, zIdx, Function.comp_apply] using congrFun he j
  change (T.formula.rename (fiberIndex p d)).holds env ↔ _
  rw [OrderedPolynomialFormula.rename_holds, hargs]

private def familyBoxParameterIndex (p d : ℕ) : Fin p → Fin (p + d + 1 + 1 + d) :=
  fun i => originalIndex (p + d + 1 + 1) d (Fin.castAdd d i).succ.succ

private def familyBoxCenterIndex (p d : ℕ) : Fin d → Fin (p + d + 1 + 1 + d) :=
  fun i => originalIndex (p + d + 1 + 1) d (Fin.natAdd p i).succ.succ

private noncomputable def boxIncidentFormula (T : PolynomiallyDefinableSet K (d + 1)) :
    OrderedPolynomialFormula (T.parameterCount + d + 1 + 1) :=
  let p := T.parameterCount
  let n := p + d + 1 + 1
  let t := originalIndex n d 0
  let r := originalIndex n d (0 : Fin (p + d + 1)).succ
  let z := prependedIndex n d
  .conj (.quantifierFree (.test .gt (X (0 : Fin (p + d + 1)).succ)))
    (.existsBlock d (.conj
      (T.formula.rename (Fin.cons t (prependVector (familyBoxParameterIndex p d) d z)))
      (.quantifierFree (boxTests r z (familyBoxCenterIndex p d)))))

/-- The parameters at which the fiber meets the fixed open coordinate box. -/
noncomputable def boxIncidence (T : PolynomiallyDefinableSet K (d + 1))
    (center : Fin d → K) (r : K) : PolynomiallyDefinableSet K 1 :=
  ⟨T.parameterCount + d + 1, Fin.cons r (Fin.append T.parameters center), T.boxIncidentFormula⟩

/-- The box-incidence formula describes intersection with the selected fiber. -/
theorem mem_boxIncidence_iff [IsStrictOrderedRing K] (T : PolynomiallyDefinableSet K (d + 1))
    (center : Fin d → K) (r t : K) :
    t ∈ (T.boxIncidence center r).scalars ↔
      0 < r ∧ ∃ z ∈ (T.parameterFiber t).points, ∀ i, |z i - center i| < r := by
  let p := T.parameterCount
  let n := p + d + 1 + 1
  let old : Fin n → K := Fin.cons t (Fin.cons r (Fin.append T.parameters center))
  let pointIndex := prependedIndex n d
  let centerIndex := familyBoxCenterIndex p d
  let paramIndex := familyBoxParameterIndex p d
  let tIdx := originalIndex n d 0
  let rIdx := originalIndex n d (0 : Fin (p + d + 1)).succ
  change signTestInField .gt (eval₂ (Int.castRingHom K) old (X (0 : Fin (p + d + 1)).succ)) ∧
    (OrderedPolynomialFormula.existsBlock d (.conj
      (T.formula.rename (Fin.cons tIdx (prependVector paramIndex d pointIndex)))
      (.quantifierFree (boxTests rIdx pointIndex centerIndex)))).holds old ↔ _
  rw [eval₂_X, OrderedPolynomialFormula.holds_existsBlock]
  change (0 < r ∧ ∃ z, _) ↔ _
  apply and_congr_right'
  apply exists_congr
  intro z
  let env := prependVector old d z
  have hp : env ∘ paramIndex = T.parameters := by
    funext i
    change prependVector old d z (originalIndex n d (Fin.castAdd d i).succ.succ) = T.parameters i
    rw [prependVector_originalIndex]
    simp [old]
  have hx : env ∘ pointIndex = z := by
    funext i
    exact prependVector_prependedIndex old d z i
  have hc (i : Fin d) : env (centerIndex i) = center i := by
    change prependVector old d z (originalIndex n d (Fin.natAdd p i).succ.succ) = center i
    rw [prependVector_originalIndex]
    simp [old, p]
  have hr : env rIdx = r := by simp [env, rIdx, old]
  have ht : env tIdx = t := by simp [env, tIdx, old]
  have he : env ∘ prependVector paramIndex d pointIndex = prependVector T.parameters d z := by
    rw [← prependVector_comp, hp, hx]
  have ha :
      env ∘ Fin.cons tIdx (prependVector paramIndex d pointIndex) =
        Fin.cons t (prependVector T.parameters d z) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using ht
    · simpa using congrFun he j
  change (T.formula.rename (Fin.cons tIdx (prependVector paramIndex d pointIndex))).holds env ∧
      (boxTests rIdx pointIndex centerIndex).holds env ↔ _
  rw [OrderedPolynomialFormula.rename_holds, ha, boxTests_holds, hr, mem_parameterFiber_iff]
  simp only [hc, show ∀ i, env (pointIndex i) = z i from congrFun hx]

omit [LinearOrder K] in
/-- Extending the parameters of a box-incidence set extends its family
and the box coordinates. -/
theorem mapParameters_boxIncidence {L : Type*} [Field L] (f : K →+* L)
    (T : PolynomiallyDefinableSet K (d + 1)) (center : Fin d → K) (r : K) :
    (T.boxIncidence center r).mapParameters f = (T.mapParameters f).boxIncidence (f ∘ center)
      (f r) := by
  have hparams : f ∘ Fin.cons r (Fin.append T.parameters center) =
      (Fin.cons (f r) (Fin.append (f ∘ T.parameters) (f ∘ center)) : Fin (T.parameterCount + d +
        1) → L) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · refine Fin.addCases ?_ ?_ j <;> intro k <;> simp
  unfold boxIncidence mapParameters
  rw [hparams]
  rfl

end PolynomialSystems.PolynomiallyDefinableSet
