import SchubertSandwich.RealAlgebraicSets.Roadmaps.AlgebraicParameterSpecialization
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmConnectedLimits

/-! # Definable families for sets with algebraic infinitesimal parameters -/

namespace PolynomialSystems.PolynomiallyDefinableSet

open RealAlgebraicSets

variable {K : Type*} [Field K] [LinearOrder K] {m n : ℕ}

private abbrev PackedIndex (graph : Fin m → PolynomiallyDefinableSet K 2) :=
  (i : Fin m) × Fin (graph i).parameterCount

private noncomputable def packIndex (graph : Fin m → PolynomiallyDefinableSet K 2) :
    Fin (Fintype.card (PackedIndex graph)) ≃ PackedIndex graph :=
  (Fintype.equivFin _).symm

/-- Replace every coefficient in a formula by an existentially bound
coordinate whose graph over the new family parameter is prescribed. -/
noncomputable def familyFromParameterGraphs
    (graph : Fin m → PolynomiallyDefinableSet K 2) (f : OrderedPolynomialFormula (m + n)) :
    PolynomiallyDefinableSet K (n + 1) :=
  let p := Fintype.card (PackedIndex graph)
  let e := packIndex graph
  let constant (j : Fin p) := (graph (e j).1).parameters (e j).2
  let base := p + n + 1
  let old := originalIndex base m
  let values := prependedIndex base m
  let point := prependedIndex p (n + 1)
  let paramAt (i : Fin m) (j : Fin (graph i).parameterCount) :=
    old (originalIndex p (n + 1) (e.symm ⟨i, j⟩))
  let freeAt (i : Fin m) : Fin 2 → Fin (base + m) :=
    Fin.cons (values i) (fun _ => old (point 0))
  let graphs := OrderedPolynomialFormula.allFin m fun i =>
    (graph i).formula.rename (prependVector (paramAt i) 2 (freeAt i))
  let body := f.rename (prependVector values n (old ∘ point ∘ Fin.succ))
  ⟨p, constant, .existsBlock m (.conj graphs body)⟩

omit [LinearOrder K] in
/-- The family formula uses the coefficient vector from the selected graph
values at its first free coordinate. -/
theorem mem_familyFromParameterGraphs_iff {L : Type*} [Field L] [LinearOrder L]
    (g : K →+* L) (graph : Fin m → PolynomiallyDefinableSet K 2)
    (f : OrderedPolynomialFormula (m + n)) (t : L) (x : Fin n → L) :
    Fin.cons t x ∈ ((familyFromParameterGraphs graph f).mapParameters g).points ↔
      ∃ c : Fin m → L, (∀ i, Fin.cons (c i) (fun _ => t) ∈ ((graph i).mapParameters g).points) ∧
        f.holds (prependVector c n x) := by
  classical
  let p := Fintype.card (PackedIndex graph)
  let e := packIndex graph
  let constant (j : Fin p) := (graph (e j).1).parameters (e j).2
  let base := p + n + 1
  let old := originalIndex base m
  let values := prependedIndex base m
  let point := prependedIndex p (n + 1)
  let paramAt (i : Fin m) (j : Fin (graph i).parameterCount) :=
    old (originalIndex p (n + 1) (e.symm ⟨i, j⟩))
  let freeAt (i : Fin m) : Fin 2 → Fin (base + m) :=
    Fin.cons (values i) (fun _ => old (point 0))
  let graphFormula (i : Fin m) :=
    (graph i).formula.rename (prependVector (paramAt i) 2 (freeAt i))
  let body := f.rename (prependVector values n (old ∘ point ∘ Fin.succ))
  let env := prependVector (g ∘ constant) (n + 1) (Fin.cons t x)
  let whole (c : Fin m → L) := prependVector env m c
  have houter (c : Fin m → L) (i : Fin base) : whole c (old i) = env i :=
    prependVector_originalIndex _ _ _ _
  have hvalue (c : Fin m → L) : whole c ∘ values = c := by
    funext i
    exact prependVector_prependedIndex _ _ _ _
  have hpoint (c : Fin m → L) : whole c ∘ old ∘ point = Fin.cons t x := by
    funext i
    change whole c (old (point i)) = _
    rw [houter]
    exact prependVector_prependedIndex _ _ _ _
  have hparam (c : Fin m → L) (i : Fin m) :
      whole c ∘ paramAt i = g ∘ (graph i).parameters := by
    funext j
    change whole c (old (originalIndex p (n + 1) (e.symm ⟨i, j⟩))) = _
    rw [houter]
    change prependVector (g ∘ constant) (n + 1) (Fin.cons t x)
      (originalIndex p (n + 1) (e.symm ⟨i, j⟩)) = _
    rw [prependVector_originalIndex]
    exact congrArg (fun z : PackedIndex graph => g ((graph z.1).parameters z.2))
      (e.apply_symm_apply ⟨i, j⟩)
  have hfree (c : Fin m → L) (i : Fin m) : whole c ∘ freeAt i = Fin.cons (c i) (fun _ => t) := by
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · exact congrFun (hvalue c) i
    · exact congrFun (hpoint c) 0
  have hpoint' (c : Fin m → L) : whole c ∘ (old ∘ point ∘ Fin.succ) = x := by
    funext i
    exact congrFun (hpoint c) i.succ
  change (OrderedPolynomialFormula.existsBlock m
    (.conj (OrderedPolynomialFormula.allFin m graphFormula) body)).holds env ↔ _
  rw [OrderedPolynomialFormula.holds_existsBlock]
  apply exists_congr
  intro c
  change (OrderedPolynomialFormula.allFin m graphFormula).holds (whole c) ∧ body.holds (whole c) ↔ _
  rw [OrderedPolynomialFormula.holds_allFin]
  apply and_congr
  · apply forall_congr'
    intro i
    change ((graph i).formula.rename _).holds (whole c) ↔ _
    rw [OrderedPolynomialFormula.rename_holds, ← prependVector_comp, hparam, hfree]
    rfl
  · change (f.rename _).holds (whole c) ↔ _
    rw [OrderedPolynomialFormula.rename_holds, ← prependVector_comp, hvalue, hpoint']

end PolynomialSystems.PolynomiallyDefinableSet

namespace RealAlgebraicSets

open PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- Every definable set in the algebraic infinitesimal extension is the
infinitesimal fiber of a family defined over the old field. -/
theorem exists_old_parameter_family (S : PolynomiallyDefinableSet (InfinitesimalField K) n) :
    ∃ T : PolynomiallyDefinableSet K (n + 1),
      ((T.mapParameters (infinitesimalFieldConstant K)).parameterFiber
        (boundedInfinitesimalParameter K).val).points = S.points := by
  classical
  let η := (boundedInfinitesimalParameter K).val
  let g := infinitesimalFieldConstant K
  choose G hG using fun i => exists_definable_infinitesimal_coeff (S.parameters i)
  refine ⟨familyFromParameterGraphs G S.formula, ?_⟩
  ext x
  rw [mem_parameterFiber_iff]
  change Fin.cons η x ∈ ((familyFromParameterGraphs G S.formula).mapParameters g).points ↔ _
  rw [mem_familyFromParameterGraphs_iff]
  constructor
  · rintro ⟨c, hc, hb⟩
    have he : c = S.parameters := funext fun i => ((hG i).1 (c i)).mp (hc i)
    change S.formula.holds (prependVector S.parameters n x)
    exact he ▸ hb
  · intro hx
    exact ⟨S.parameters, fun i => ((hG i).1 (S.parameters i)).mpr rfl, hx⟩

variable [IsRealClosed K]

/-- A bounded definable set's standard-part image is closed and definable.
Definable connectedness is preserved by taking its standard-part image. -/
theorem exists_definable_standardPart_limit (hK : HasQuadraticFactors K)
    (S : PolynomiallyDefinableSet (InfinitesimalField K) n) :
    ∃ P : PolynomiallyDefinableSet K n,
      P.points = standardPartImage (infinitesimalFieldConstant K) S.points ∧
      boxClosure P.points ⊆ P.points ∧
      (IsDefinablyConnected S.points → ∀ R : K, 0 < R →
        (∀ z ∈ S.points, ∀ i, |z i| ≤ infinitesimalFieldConstant K R) →
        IsDefinablyConnected P.points) := by
  obtain ⟨T, hT⟩ := exists_old_parameter_family S
  let P := positiveFamilyClosureDescription T
  have hP : P.points = positiveFamilyClosure T := positiveFamilyClosureDescription_points T
  have hstd := standardPartFiber_eq_positiveClosure hK
    (hasQuadraticFactors_infinitesimalField hK) (infinitesimalFieldConstant K)
    (infinitesimalFieldConstant_strictMono K) (boundedInfinitesimalParameter_pos K)
    (boundedParameter_infinitesimalOver K) T
  rw [hT] at hstd
  have he := hP.trans hstd.symm
  have hc : boxClosure P.points ⊆ P.points :=
    hP.symm ▸ boxClosure_positiveFamilyClosure_subset T
  exact ⟨P, he, hc, fun hconn _ hR hbound =>
    isDefinablyConnected_standardPart hK S P he hc hconn hR hbound⟩

end RealAlgebraicSets
