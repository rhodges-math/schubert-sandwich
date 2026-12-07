import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRootOrdinalFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmCoefficientParameters
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmDefinableStandardParts
import SchubertSandwich.RealAlgebraicSets.Roadmaps.AlgebraicRelation

/-! # Representing algebraic parameters by roots over the base field -/

namespace RealAlgebraicSets

open Polynomial PolynomialSystems PolynomiallyDefinableSet

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private noncomputable def specializeCoefficient (t : InfinitesimalField K) :
    Polynomial K →+* InfinitesimalField K :=
  Polynomial.eval₂RingHom (infinitesimalFieldConstant K) t

private theorem specializeCoefficient_comp_germ :
    (algebraMap (InfinitesimalField K) (InfinitesimalGerm K)).comp
      (specializeCoefficient (boundedInfinitesimalParameter K).val) =
        Polynomial.eval₂RingHom (constantGerm K) (positiveInfinitesimal K) := by
  apply RingHom.ext
  intro q
  change (algebraMap (InfinitesimalField K) (InfinitesimalGerm K))
    (q.eval₂ (infinitesimalFieldConstant K) (boundedInfinitesimalParameter K).val) =
      q.eval₂ (constantGerm K) (positiveInfinitesimal K)
  rw [Polynomial.hom_eval₂]
  rfl

/-- Evaluation at the algebraic extension's infinitesimal is injective
on the old univariate polynomial ring. -/
theorem infinitesimalCoeffEval_injective :
    Function.Injective (Polynomial.eval₂RingHom (infinitesimalFieldConstant K)
      (boundedInfinitesimalParameter K).val) := by
  let e := algebraMap (InfinitesimalField K) (InfinitesimalGerm K)
  let η := (boundedInfinitesimalParameter K).val
  intro p q hpq
  by_contra hp
  have hne : p - q ≠ 0 := sub_ne_zero.mpr hp
  have hz : (e.comp (specializeCoefficient η)) (p - q) = 0 := by
    rw [map_sub, RingHom.comp_apply, show specializeCoefficient η p = specializeCoefficient η q
      from hpq,
      RingHom.comp_apply, sub_self]
  rw [specializeCoefficient_comp_germ] at hz
  exact eval₂_positiveInfinitesimal_ne_zero K _ hne hz

private theorem specializeCoefficient_algebraic_relation
    (x : InfinitesimalField K) :
    ∃ p : Polynomial (Polynomial K),
      p.map (specializeCoefficient (boundedInfinitesimalParameter K).val) ≠ 0 ∧
      (p.map (specializeCoefficient (boundedInfinitesimalParameter K).val)).IsRoot x := by
  let e := algebraMap (InfinitesimalField K) (InfinitesimalGerm K)
  let η := (boundedInfinitesimalParameter K).val
  have hcomp : e.comp (specializeCoefficient η) =
      Polynomial.eval₂RingHom (constantGerm K) (positiveInfinitesimal K) :=
        specializeCoefficient_comp_germ
  have hinj : Function.Injective (specializeCoefficient η) := infinitesimalCoeffEval_injective
  obtain ⟨p, hp, hroot⟩ := exists_bivariate_relation_of_adjoin
    (mem_algebraicClosure_iff.mp x.property)
  refine ⟨p, fun h => hp ((Polynomial.map_injective _ hinj) (h.trans (Polynomial.map_zero _).symm)),
    ?_⟩
  apply e.injective
  rw [map_zero, ← Polynomial.eval₂_at_apply, Polynomial.eval₂_map, hcomp]
  have hh : Polynomial.eval₂RingHom (constantGerm K) (positiveInfinitesimal K) =
      (Polynomial.aeval (positiveInfinitesimal K)).toRingHom := rfl
  rw [hh]
  change p.eval₂ (Polynomial.aeval (positiveInfinitesimal K)).toRingHom
    (x : InfinitesimalGerm K) = 0
  rwa [← aevalAeval_eq_eval₂_aeval]

private noncomputable def bivariateAsMvPolynomial (p : Polynomial (Polynomial K)) :
    MvPolynomial (Fin 2) K :=
  p.eval₂ (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) (MvPolynomial.X 0)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem eval₂_bivariateAsMvPolynomial {L : Type*} [Field L]
    (f : K →+* L) (p : Polynomial (Polynomial K)) (t x : L) :
    MvPolynomial.eval₂ f (Fin.cons x (fun _ => t)) (bivariateAsMvPolynomial p) =
      (p.map (Polynomial.eval₂RingHom f t)).eval x := by
  let h : MvPolynomial (Fin 2) K →+* L := MvPolynomial.eval₂Hom f (Fin.cons x (fun _ => t))
  change h (bivariateAsMvPolynomial p) = _
  rw [bivariateAsMvPolynomial, Polynomial.hom_eval₂, Polynomial.eval_map]
  have hh : h.comp (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)) =
      Polynomial.eval₂RingHom f t := by
    apply RingHom.ext
    intro q
    change h (q.eval₂ MvPolynomial.C (MvPolynomial.X 1)) = q.eval₂ f t
    rw [Polynomial.hom_eval₂]
    congr 1
    · apply RingHom.ext
      intro a
      simp [h]
    · simp [h]
  rw [hh]
  simp [h]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Present the roots of a bivariate polynomial with its coefficients
as parameters of an integer polynomial formula. -/
theorem exists_bivariate_root_formula (p : Polynomial (Polynomial K)) :
    ∃ S : PolynomiallyDefinableSet K 2, ∀ (L : Type*) [Field L] [LinearOrder L]
      (f : K →+* L) (t x : L),
      S.formula.holds (Fin.cons x (Fin.cons t (f ∘ S.parameters))) ↔
        (p.map (eval₂RingHom f t)).IsRoot x := by
  obtain ⟨S, hS⟩ := exists_parameterized_signFormula
    (fun _ : Fin 1 => bivariateAsMvPolynomial p) (fun _ => .eq) (.atom 0)
  refine ⟨S, fun L _ _ f t x => ?_⟩
  have h := hS L f (Fin.cons x (fun _ => t))
  change S.formula.holds (Fin.cons x (Fin.cons t (f ∘ S.parameters))) ↔ _ at h
  simpa only [Polynomial.IsRoot, SignFormula.holds, signTestInField,
    eval₂_bivariateAsMvPolynomial] using h

/-- An algebraic element is isolated by a definable root-order condition
whose coefficients lie in the old field and whose free parameter is the
new infinitesimal. -/
theorem exists_definable_infinitesimal_coeff (a : InfinitesimalField K) :
    ∃ S : PolynomiallyDefinableSet K 2, (∀ x : InfinitesimalField K,
      Fin.cons x (fun _ => (boundedInfinitesimalParameter K).val) ∈
        (S.mapParameters (infinitesimalFieldConstant K)).points ↔ x = a) ∧
      (∀ t x y : K, Fin.cons x (fun _ => t) ∈ S.points →
        Fin.cons y (fun _ => t) ∈ S.points → x = y) ∧
      ∃ p : Polynomial (Polynomial K), ∃ r : ℕ, p ≠ 0 ∧
        ∀ t x : K, (p.map (evalRingHom t)) ≠ 0 →
          (Fin.cons x (fun _ => t) ∈ S.points ↔
            (p.map (evalRingHom t)).IsRoot x ∧ rootsBelow (p.map (evalRingHom t)) x = r) := by
  let f := infinitesimalFieldConstant K
  let η := (boundedInfinitesimalParameter K).val
  obtain ⟨p, hp, ha⟩ := specializeCoefficient_algebraic_relation a
  let q := p.map (specializeCoefficient η)
  obtain ⟨T, hT⟩ := exists_bivariate_root_formula p
  have hzero (x : InfinitesimalField K) :
      T.formula.holds (Fin.cons x (Fin.cons η (f ∘ T.parameters))) ↔ q.IsRoot x :=
    hT (InfinitesimalField K) f η x
  let S : PolynomiallyDefinableSet K 2 := ⟨T.parameterCount, T.parameters,
    T.formula.selectRootOrdinal (rootsBelow q a)⟩
  refine ⟨S, fun x => ?_, (fun t x y hx hy => ?_), p, rootsBelow q a, ?_, fun t x hpt => ?_⟩
  · change (T.formula.selectRootOrdinal (rootsBelow q a)).holds
      (Fin.cons x (Fin.cons η (f ∘ T.parameters))) ↔ x = a
    rw [OrderedPolynomialFormula.holds_selectRootOrdinal]
    simp only [hzero]
    rw [← rootsBelow_eq_iff_exists_enumeration (p := q) hp x (rootsBelow q a)]
    exact ⟨fun h => (rootsBelow_strictMonoOn (p := q) hp).injOn h.1 ha h.2,
      fun h => h.symm ▸ ⟨ha, rfl⟩⟩
  · exact T.formula.eq_of_holds_selectRootOrdinal (rootsBelow q a)
      (Fin.cons t T.parameters) hx hy
  · intro h
    exact hp (by simp [h])
  · have hzero' (x : K) : T.formula.holds (Fin.cons x (Fin.cons t T.parameters)) ↔
        (p.map (evalRingHom t)).IsRoot x := hT K (RingHom.id K) t x
    change (T.formula.selectRootOrdinal (rootsBelow q a)).holds
      (Fin.cons x (Fin.cons t T.parameters)) ↔ _
    rw [OrderedPolynomialFormula.holds_selectRootOrdinal]
    simp only [hzero']
    rw [← rootsBelow_eq_iff_exists_enumeration hpt]

end RealAlgebraicSets
