import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableParameterFamilies
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableSetOperations
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableIntervals
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RootOrdinalContinuity

/-! # Definable approach to a point in the closure -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems PolynomiallyDefinableSet

universe u

variable {K : Type u} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n : ℕ}

private theorem exists_infinitesimally_near (hK : HasQuadraticFactors K)
    (S : PolynomiallyDefinableSet K n) {x : Fin n → K} (hx : x ∈ boxClosure S.points) :
    ∃ z ∈ (S.mapParameters (infinitesimalFieldConstant K)).points,
      ∀ i, |z i - infinitesimalFieldConstant K (x i)| < (boundedInfinitesimalParameter K).val := by
  let f := infinitesimalFieldConstant K
  let η := (boundedInfinitesimalParameter K).val
  let radius := S.radiusQuery x
  have hη : η ∈ (radius.mapParameters f).scalars := by
    apply (radius.mem_parameterScalars_iff_small hK
      (hasQuadraticFactors_infinitesimalField hK) f (infinitesimalFieldConstant_strictMono K)
      (boundedInfinitesimalParameter_pos K) (boundedParameter_infinitesimalOver K)).mpr
    intro δ hδ
    refine ⟨δ / 2, ⟨half_pos hδ, half_lt_self hδ⟩, ?_⟩
    exact (S.mem_radiusQuery_iff x (δ / 2)).mpr ⟨half_pos hδ, hx _ (half_pos hδ)⟩
  change η ∈ ((S.radiusQuery x).mapParameters f).scalars at hη
  rw [mapParameters_radiusQuery] at hη
  exact ((S.mapParameters f).mem_radiusQuery_iff (f ∘ x) η).mp hη |>.2

private noncomputable def cone (center : Fin n → K) : PolynomiallyDefinableSet K (n + 1) :=
  let param (i : Fin n) := (originalIndex n n i).succ
  let coords (i : Fin n) := (prependedIndex n n i).succ
  ⟨n, center, .quantifierFree (boxTests 0 coords param)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem mem_cone_iff {L : Type*} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
    (f : K →+* L) (x : Fin n → K) (t : L) (z : Fin n → L) :
    Fin.cons t z ∈ ((cone x).mapParameters f).points ↔ ∀ i, |z i - f (x i)| < t := by
  let env := prependVector (f ∘ x) n z
  let param (i : Fin n) := (originalIndex n n i).succ
  let coords (i : Fin n) := (prependedIndex n n i).succ
  change (boxTests 0 coords param).holds (Fin.cons t env) ↔ _
  rw [boxTests_holds]
  simp only [coords, param, Fin.cons_zero, Fin.cons_succ, env, prependVector_prependedIndex,
    prependVector_originalIndex, Function.comp_apply]

private def fiberIndex (n : ℕ) : Fin (n + 1) → Fin (1 + n) :=
  Fin.cons (originalIndex 1 n 0) (prependedIndex 1 n)

private noncomputable def nonemptyFiber (T : PolynomiallyDefinableSet K (n + 1)) :
    PolynomiallyDefinableSet K 1 :=
  (T.pullCoordinates (fiberIndex n)).projectFirst

omit [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] in
private theorem mem_nonemptyFiber_iff {L : Type*} [Field L] [LinearOrder L]
    (g : K →+* L) (T : PolynomiallyDefinableSet K (n + 1)) (t : L) :
    t ∈ ((nonemptyFiber T).mapParameters g).scalars ↔
      ∃ y : Fin n → L, Fin.cons t y ∈ (T.mapParameters g).points := by
  change t ∈ ((nonemptyFiber (T.mapParameters g))).scalars ↔ _
  rw [mem_scalars_iff, nonemptyFiber, mem_projectFirst_iff]
  apply exists_congr
  intro y
  rw [mem_pullCoordinates_iff]
  have he : prependVector (fun _ : Fin 1 => t) n y ∘ fiberIndex n = Fin.cons t y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact prependVector_originalIndex _ _ _ _
    · exact prependVector_prependedIndex _ _ _ _
  rw [he]

private theorem exists_approach_root_graph (hK : HasQuadraticFactors K)
    (S : PolynomiallyDefinableSet K n) {x : Fin n → K} (hx : x ∈ boxClosure S.points) :
    ∃ T : PolynomiallyDefinableSet K (n + 1),
      ∃ (p : Fin n → Polynomial (Polynomial K)) (r : Fin n → ℕ), (∀ i, p i ≠ 0) ∧
        ∃ ε > 0, ∀ t ∈ Ioo 0 ε,
          (∃! y : Fin n → K, Fin.cons t y ∈ T.points) ∧
          ∀ y : Fin n → K, Fin.cons t y ∈ T.points →
            (y ∈ S.points ∧ ∀ i, |y i - x i| < t) ∧
            ∀ i, ((p i).map (Polynomial.evalRingHom t)) ≠ 0 →
              ((p i).map (Polynomial.evalRingHom t)).IsRoot (y i) ∧
                rootsBelow ((p i).map (Polynomial.evalRingHom t)) (y i) = r i := by
  classical
  let f := infinitesimalFieldConstant K
  let η := (boundedInfinitesimalParameter K).val
  obtain ⟨z, hz, hnear⟩ := exists_infinitesimally_near hK S hx
  choose G hG using fun i => exists_definable_infinitesimal_coeff (z i)
  choose p r hp using fun i => (hG i).2.2
  let equality : OrderedPolynomialFormula (n + n) := .allFin n fun i =>
    .coordinateEq (prependedIndex n n i) (originalIndex n n i)
  let A := familyFromParameterGraphs G equality
  let T := A.inter ((S.pullCoordinates Fin.succ).inter (cone x))
  have hGspec (i : Fin n) := (hG i).1 (z i)
  have equality_holds {L : Type u} [Field L] [LinearOrder L] (c y : Fin n → L) :
      equality.holds (prependVector c n y) ↔ y = c := by
    simp only [equality, OrderedPolynomialFormula.holds_allFin,
      OrderedPolynomialFormula.holds_coordinateEq,
      prependVector_prependedIndex, prependVector_originalIndex]
    exact ⟨fun h => funext h, fun h i => congrFun h i⟩
  have T_holds {L : Type u} [Field L] [LinearOrder L] [IsStrictOrderedRing L]
      (f' : K →+* L) (t : L) (y : Fin n → L) :
      Fin.cons t y ∈ (T.mapParameters f').points ↔
        Fin.cons t y ∈ (A.mapParameters f').points ∧ y ∈ (S.mapParameters f').points ∧
        ∀ i, |y i - f' (x i)| < t := by
    rw [show T = A.inter ((S.pullCoordinates Fin.succ).inter (cone x)) from rfl,
      mapParameters_inter, mapParameters_inter, PolynomiallyDefinableSet.mem_inter_iff,
      PolynomiallyDefinableSet.mem_inter_iff,
      mem_cone_iff]
    change _ ∧ Fin.cons t y ∈ ((S.mapParameters f').pullCoordinates Fin.succ).points ∧ _ ↔ _
    rw [mem_pullCoordinates_iff]
    rfl
  have hzA : Fin.cons η z ∈ (A.mapParameters f).points := by
    rw [mem_familyFromParameterGraphs_iff]
    exact ⟨z, fun i => (hGspec i).mpr rfl, (equality_holds z z).mpr rfl⟩
  have hη : η ∈ ((nonemptyFiber T).mapParameters f).scalars :=
    (mem_nonemptyFiber_iff f T η).mpr ⟨z, (T_holds f η z).mpr ⟨hzA, hz, hnear⟩⟩
  have hsmall := ((nonemptyFiber T).mem_parameterScalars_iff_small hK
    (hasQuadraticFactors_infinitesimalField hK) f (infinitesimalFieldConstant_strictMono K)
    (boundedInfinitesimalParameter_pos K) (boundedParameter_infinitesimalOver K)).mp hη
  obtain ⟨ε, hε, hconst⟩ := (nonemptyFiber T).scalars_const_near_zero hK
  obtain ⟨u, hu, hu'⟩ := hsmall ε hε
  refine ⟨T, p, r, fun i => (hp i).1, ε, hε, fun t ht => ?_⟩
  have ht' := (hconst u hu t ht).mp hu'
  obtain ⟨y, hy⟩ := (mem_nonemptyFiber_iff (RingHom.id K) T t).mp ht'
  have hy' := (T_holds (RingHom.id K) t y).mp hy
  refine ⟨⟨y, hy, fun w hw => ?_⟩, fun w hw => ?_⟩
  · have hw' := (T_holds (RingHom.id K) t w).mp hw
    obtain ⟨cy, hcy, heqY⟩ := (mem_familyFromParameterGraphs_iff (RingHom.id K) G equality t
      y).mp hy'.1
    obtain ⟨cw, hcw, heqW⟩ := (mem_familyFromParameterGraphs_iff (RingHom.id K) G equality t
      w).mp hw'.1
    rw [(equality_holds cw w).mp heqW, (equality_holds cy y).mp heqY]
    exact funext fun i => (hG i).2.1 t (cw i) (cy i) (hcw i) (hcy i)
  · have hw' := (T_holds (RingHom.id K) t w).mp hw
    obtain ⟨cw, hcw, heqW⟩ := (mem_familyFromParameterGraphs_iff (RingHom.id K) G equality t
      w).mp hw'.1
    refine ⟨hw'.2, fun i hnon => ?_⟩
    rw [(equality_holds cw w).mp heqW]
    exact ((hp i).2 t (cw i) hnon).mp (hcw i)

end RealAlgebraicSets
