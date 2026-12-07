import SchubertSandwich.SchubertIntersections.PluckerPencilLineEvaluation
import SchubertSandwich.SchubertIntersections.PluckerPencilEvaluation
import SchubertSandwich.SchubertIntersections.ForMathlib.ClosedPointImage

/-! # Complex points in the fibers over the fixed pencil line -/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties
open FlagVarieties.Foundations.QuotientCharts

private abbrev pencilCoefficients :
    Spec (CommRingCat.of (Polynomial ℂ)) ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ))

private theorem pencilCoefficients_finiteType : LocallyOfFiniteType pencilCoefficients := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

/-- An evaluated flag in a closed support lifts to the corresponding subscheme. -/
theorem pencilFlagPoint_lift {n : ℕ} (t : ℂ) (P : CoordinateFlag ℂ n)
    (I : (FlagScheme (Polynomial ℂ) n).IdealSheafData)
    (hP : pencilFlagPoint t P (IsLocalRing.closedPoint ℂ) ∈ I.support) :
    ∃ x : Spec (CommRingCat.of ℂ) ⟶ I.subscheme, x ≫ I.subschemeι = pencilFlagPoint t P := by
  let q := FlagScheme.toSpec (Polynomial ℂ) n ≫ pencilCoefficients
  have : LocallyOfFiniteType pencilCoefficients := pencilCoefficients_finiteType
  have : LocallyOfFiniteType q := by dsimp only [q]; infer_instance
  have hscalar : pencilFlagPoint t P ≫ q = 𝟙 _ := by
    change pencilFlagPoint t P ≫ FlagScheme.toSpec (Polynomial ℂ) n ≫ pencilCoefficients = 𝟙 _
    rw [pencilFlagPoint_toSpec_assoc]
    exact pencilEvaluation_coefficients t
  have hmem : pencilFlagPoint t P (IsLocalRing.closedPoint ℂ) ∈ Set.range I.subschemeι :=
    Scheme.IdealSheafData.range_subschemeι I ▸ hP
  obtain ⟨x, _, hx⟩ := exists_point_lift_of_mem_range (I.subschemeι ≫ q) q I.subschemeι
    rfl (pencilFlagPoint t P) hscalar hmem
  exact ⟨x, hx⟩

/-- A fiber of a closed ambient pencil locus over an evaluated pair has a complex flag
point exactly when the translating pair lies in the projection image. -/
theorem pencilSubschemeProjection_mem_range {n : ℕ}
    (I : (ambient (Polynomial ℂ) n).IdealSheafData) (t : ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    (pencilEvaluation t ≫ pencilParameterLine gh) (IsLocalRing.closedPoint ℂ) ∈
      Set.range (I.subschemeι ≫ parameters (Polynomial ℂ) n) ↔
    ∃ P : CoordinateFlag ℂ n, pencilAmbientPoint t P gh (IsLocalRing.closedPoint ℂ) ∈ I.support :=
  by
    constructor
    · intro hy
      let y := pencilEvaluation t ≫ pencilParameterLine gh
      let q := pairToSpec (Polynomial ℂ) n ≫ pencilCoefficients
      let f := I.subschemeι ≫ parameters (Polynomial ℂ) n
      have : LocallyOfFiniteType pencilCoefficients := pencilCoefficients_finiteType
      have : LocallyOfFiniteType q := by dsimp only [q]; infer_instance
      have : LocallyOfFiniteType f := by dsimp only [f, parameters]; infer_instance
      have hscalar : y ≫ q = 𝟙 _ := by
        simp only [y, q, Category.assoc, pencilEvaluation_pairToSpec_assoc]
        exact pencilEvaluation_coefficients t
      obtain ⟨x, _, hx⟩ := exists_point_lift_of_mem_range (f ≫ q) q f rfl y hscalar hy
      let x' := x ≫ I.subschemeι
      have hx' : x' ≫ parameters (Polynomial ℂ) n = y := by
        simpa only [x', f, Category.assoc] using hx
      have hflag : (x' ≫ flagProjection (Polynomial ℂ) n) ≫
          FlagScheme.toSpec (Polynomial ℂ) n = pencilEvaluation t := by
        rw [Category.assoc, flagProjection, pullback.condition, ← Category.assoc, hx']
        exact pencilEvaluation_pairToSpec t gh
      let : Algebra (Polynomial ℂ) ℂ := (Polynomial.evalRingHom t).toAlgebra
      obtain ⟨P, hP⟩ := FlagScheme.exists_eq_ofRingFlag (x' ≫ flagProjection (Polynomial ℂ) n) hflag
      have hpoint : x' = pencilAmbientPoint t P gh := by
        apply pullback.hom_ext
        · rw [pencilAmbientPoint_flag]
          exact hP.symm
        · rw [pencilAmbientPoint_pair]
          exact hx'
      refine ⟨P, ?_⟩
      rw [← hpoint]
      change x' (IsLocalRing.closedPoint ℂ) ∈ (I.support : Set (ambient (Polynomial ℂ) n))
      rw [← Scheme.IdealSheafData.range_subschemeι]
      exact ⟨x (IsLocalRing.closedPoint ℂ), rfl⟩
    · rintro ⟨P, hP⟩
      change pencilAmbientPoint t P gh (IsLocalRing.closedPoint ℂ) ∈
        (I.support : Set (ambient (Polynomial ℂ) n)) at hP
      rw [← Scheme.IdealSheafData.range_subschemeι] at hP
      obtain ⟨x, hx⟩ := hP
      refine ⟨x, ?_⟩
      change parameters (Polynomial ℂ) n (I.subschemeι x) = _
      rw [hx]
      exact congrArg (fun f : Spec (CommRingCat.of ℂ) ⟶ pairScheme (Polynomial ℂ) n =>
        f (IsLocalRing.closedPoint ℂ)) (pencilAmbientPoint_pair t P gh)

/-- The algebraic pencil equation at an evaluated ambient point is the analytic equation. -/
theorem pencilAmbientPoint_mem_zeroLocus {n : ℕ} (a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (t : ℂ) (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilAmbientPoint t P gh (IsLocalRing.closedPoint ℂ) ∈
      pencilZeroLocus (Polynomial ℂ) a b cut Polynomial.X ↔
      P ∈ pluckerPencilSet a b cut (gh.1⁻¹).val (gh.2⁻¹).val t := by
  let : Algebra (Polynomial ℂ) ℂ := (Polynomial.evalRingHom t).toAlgebra
  have hX : algebraMap (Polynomial ℂ) ℂ Polynomial.X = t := Polynomial.eval_X
  simpa only [hX] using pencilZeroLocus_point_iff a b cut Polynomial.X (pencilAmbientPoint t P gh) P
    (gh.1⁻¹).val (gh.2⁻¹).val ((Matrix.isUnit_iff_isUnit_det _).mp (gh.1⁻¹).isUnit)
    ((Matrix.isUnit_iff_isUnit_det _).mp (gh.2⁻¹).isUnit) (pencilAmbientPoint_flag t P gh)
    (pencilAmbientPoint_inverse₂ t P gh) (pencilAmbientPoint_inverse₃ t P gh)
    (pencilAmbientPoint_scalar t P gh)

private theorem pencilAction_matrix {n : ℕ} (t : ℂ) (P : CoordinateFlag ℂ n)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pullback.lift (pencilMatrixPoint t g) (pencilFlagPoint t P)
      ((pencilMatrixPoint_toSpec t g).trans (pencilFlagPoint_toSpec t P).symm) ≫
        FlagScheme.action (Polynomial ℂ) n =
      pencilFlagPoint t (P.transport (g.val.toLinearEquiv' g.isUnit.invertible)) := by
  let : Algebra (Polynomial ℂ) ℂ := (Polynomial.evalRingHom t).toAlgebra
  unfold pencilMatrixPoint pencilFlagPoint
  rw [FlagScheme.action_point, pointEquiv_glPointOfMatrix]

/-- The first translated flag scheme point reads the analytic inverse translate. -/
@[reassoc]
theorem pencilAmbientPoint_translated₂ {n : ℕ} (t : ℂ) (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilAmbientPoint t P gh ≫ translated₂ (Polynomial ℂ) n =
      pencilFlagPoint t (inverseTranslateSecond n (P, gh)) := by
  unfold translated₂
  rw [← Category.assoc]
  have hpoint : pencilAmbientPoint t P gh ≫ pullback.lift
      (matrix₂ (Polynomial ℂ) n ≫ (GrpObj.inv (X := GLOver (Polynomial ℂ) n)).left)
      (flagProjection (Polynomial ℂ) n) (by
        rw [Category.assoc, Over.w]
        exact matrix₂_toSpec (Polynomial ℂ) n) =
        pullback.lift (pencilMatrixPoint t gh.1⁻¹) (pencilFlagPoint t P)
          ((pencilMatrixPoint_toSpec t gh.1⁻¹).trans (pencilFlagPoint_toSpec t P).symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pencilAmbientPoint_inverse₂, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pencilAmbientPoint_flag, pullback.lift_snd]
  rw [hpoint, pencilAction_matrix]
  rfl

/-- The second translated flag scheme point reads the analytic inverse translate. -/
@[reassoc]
theorem pencilAmbientPoint_translated₃ {n : ℕ} (t : ℂ) (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilAmbientPoint t P gh ≫ translated₃ (Polynomial ℂ) n =
      pencilFlagPoint t (inverseTranslateThird n (P, gh)) := by
  unfold translated₃
  rw [← Category.assoc]
  have hpoint : pencilAmbientPoint t P gh ≫ pullback.lift
      (matrix₃ (Polynomial ℂ) n ≫ (GrpObj.inv (X := GLOver (Polynomial ℂ) n)).left)
      (flagProjection (Polynomial ℂ) n) (by
        rw [Category.assoc, Over.w]
        exact matrix₃_toSpec (Polynomial ℂ) n) =
        pullback.lift (pencilMatrixPoint t gh.2⁻¹) (pencilFlagPoint t P)
          ((pencilMatrixPoint_toSpec t gh.2⁻¹).trans (pencilFlagPoint_toSpec t P).symm) := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, pencilAmbientPoint_inverse₃, pullback.lift_fst]
    · rw [Category.assoc, pullback.lift_snd, pencilAmbientPoint_flag, pullback.lift_snd]
  rw [hpoint, pencilAction_matrix]
  rfl

end SchubertIntersections.AlgebraicIncidence
