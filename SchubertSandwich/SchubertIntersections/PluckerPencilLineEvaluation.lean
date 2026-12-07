import SchubertSandwich.SchubertIntersections.PluckerPencilLine

/-! # Complex evaluation of the fixed translating-pair line -/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits FlagVarieties
open FlagVarieties.Foundations.QuotientCharts

/-- Evaluation at a complex pencil parameter as a morphism of spectra. -/
def pencilEvaluation (t : ℂ) : Spec (CommRingCat.of ℂ) ⟶ Spec (CommRingCat.of (Polynomial ℂ)) :=
  Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom t))

/-- An invertible complex matrix as a point over the chosen pencil parameter. -/
def pencilMatrixPoint {n : ℕ} (t : ℂ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Spec (CommRingCat.of ℂ) ⟶ (GLOver (Polynomial ℂ) n).left :=
  letI : Algebra (Polynomial ℂ) ℂ := (Polynomial.evalRingHom t).toAlgebra
  GLScheme.point (Polynomial ℂ) n (glPointOfMatrix (Polynomial ℂ) g.val
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit))

private theorem pencilEvaluation_glPoint {n : ℕ} (t : ℂ)
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    let g' := Matrix.GeneralLinearGroup.map (Polynomial.C : ℂ →+* Polynomial ℂ) g
    pencilEvaluation t ≫ GLScheme.point (Polynomial ℂ) n
      (glPointOfMatrix (Polynomial ℂ) g'.val ((Matrix.isUnit_iff_isUnit_det _).mp g'.isUnit)) =
        pencilMatrixPoint t g := by
  let R := Polynomial ℂ
  let : Algebra R ℂ := (Polynomial.evalRingHom t).toAlgebra
  let e : R →ₐ[R] ℂ := Algebra.ofId R ℂ
  let g' := Matrix.GeneralLinearGroup.map (Polynomial.C : ℂ →+* R) g
  let k := glPointOfMatrix R g'.val ((Matrix.isUnit_iff_isUnit_det _).mp g'.isUnit)
  let l := glPointOfMatrix R g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
  have hkl : e.comp k = l := by
    apply genericMatrix_algHom_ext
    calc
      _ = ((genericMatrix R n).map k).map e := rfl
      _ = _ := by
        simp only [k, l, genericMatrix_map_glPointOfMatrix]
        ext i j
        change (Polynomial.C (g.val i j)).eval t = g.val i j
        exact Polynomial.eval_C
  change pencilEvaluation t ≫ GLScheme.point R n k = GLScheme.point R n l
  rw [pencilEvaluation, GLScheme.point, generalLinearGroupPoint, ← Category.assoc,
    ← Spec.map_comp]
  change GLScheme.point R n (e.comp k) = GLScheme.point R n l
  rw [hkl]

/-- The evaluated translating pair projects to the original first matrix. -/
@[reassoc]
theorem pencilEvaluation_matrix₂ {n : ℕ} (t : ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilEvaluation t ≫ pencilParameterLine gh ≫ pullback.fst _ _ =
      pencilMatrixPoint t gh.1 := by
  rw [pencilParameterLine, pairPoint, pullback.lift_fst]
  exact pencilEvaluation_glPoint t gh.1

/-- The evaluated translating pair projects to the original second matrix. -/
@[reassoc]
theorem pencilEvaluation_matrix₃ {n : ℕ} (t : ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilEvaluation t ≫ pencilParameterLine gh ≫ pullback.snd _ _ =
      pencilMatrixPoint t gh.2 := by
  rw [pencilParameterLine, pairPoint, pullback.lift_snd]
  exact pencilEvaluation_glPoint t gh.2

/-- The scalar structure map of the fixed translating pair is evaluation at the parameter. -/
@[reassoc]
theorem pencilEvaluation_pairToSpec {n : ℕ} (t : ℂ)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilEvaluation t ≫ pencilParameterLine gh ≫ pairToSpec (Polynomial ℂ) n =
      pencilEvaluation t := by
  rw [pencilParameterLine_toSpec, Category.comp_id]

/-- Evaluation of the scalar constants fixes the complex base. -/
theorem pencilEvaluation_coefficients (t : ℂ) :
    pencilEvaluation t ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : ℂ →+* Polynomial ℂ)) =
      𝟙 _ := by
  rw [pencilEvaluation, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  ext c
  exact Polynomial.eval_C

/-- The scalar structure map of a complex matrix point evaluates the chosen parameter. -/
@[reassoc]
theorem pencilMatrixPoint_toSpec {n : ℕ} (t : ℂ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilMatrixPoint t g ≫ (GLOver (Polynomial ℂ) n).hom = pencilEvaluation t := by
  unfold pencilMatrixPoint GLScheme.point pencilEvaluation
  rw [generalLinearGroupPoint_toSpec]

/-- Inversion of an evaluated matrix point gives the point of the inverse matrix. -/
@[reassoc]
theorem pencilMatrixPoint_inv {n : ℕ} (t : ℂ) (g : Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilMatrixPoint t g ≫ (GrpObj.inv (X := GLOver (Polynomial ℂ) n)).left =
      pencilMatrixPoint t g⁻¹ := by
  let : Algebra (Polynomial ℂ) ℂ := (Polynomial.evalRingHom t).toAlgebra
  exact glSchemePoint_inv g

/-- A complex flag as a point over the chosen pencil parameter. -/
def pencilFlagPoint {n : ℕ} (t : ℂ) (P : CoordinateFlag ℂ n) :
    Spec (CommRingCat.of ℂ) ⟶ FlagScheme (Polynomial ℂ) n :=
  letI : Algebra (Polynomial ℂ) ℂ := (Polynomial.evalRingHom t).toAlgebra
  FlagScheme.ofRingFlag (Polynomial ℂ) P

/-- The flag point and the translating matrices are over the same scalar evaluation. -/
@[reassoc]
theorem pencilFlagPoint_toSpec {n : ℕ} (t : ℂ) (P : CoordinateFlag ℂ n) :
    pencilFlagPoint t P ≫ FlagScheme.toSpec (Polynomial ℂ) n = pencilEvaluation t := by
  let : Algebra (Polynomial ℂ) ℂ := (Polynomial.evalRingHom t).toAlgebra
  unfold pencilFlagPoint pencilEvaluation
  exact FlagScheme.ofRingFlag_toSpec P

/-- The ambient pencil point with a specified complex flag, matrices and parameter. -/
def pencilAmbientPoint {n : ℕ} (t : ℂ) (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Spec (CommRingCat.of ℂ) ⟶ ambient (Polynomial ℂ) n :=
  pullback.lift (pencilFlagPoint t P) (pencilEvaluation t ≫ pencilParameterLine gh)
    ((pencilFlagPoint_toSpec t P).trans (pencilEvaluation_pairToSpec t gh).symm)

/-- Projection to the flag of an ambient pencil point. -/
@[reassoc]
theorem pencilAmbientPoint_flag {n : ℕ} (t : ℂ) (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilAmbientPoint t P gh ≫ flagProjection (Polynomial ℂ) n = pencilFlagPoint t P := by
  rw [pencilAmbientPoint, flagProjection, pullback.lift_fst]

/-- Projection to the translating pair of an ambient pencil point. -/
@[reassoc]
theorem pencilAmbientPoint_pair {n : ℕ} (t : ℂ) (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilAmbientPoint t P gh ≫ parameters (Polynomial ℂ) n =
      pencilEvaluation t ≫ pencilParameterLine gh := by
  rw [pencilAmbientPoint, parameters, pullback.lift_snd]

/-- The polynomial base of an ambient pencil point evaluates at its parameter. -/
@[reassoc]
theorem pencilAmbientPoint_scalar {n : ℕ} (t : ℂ) (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilAmbientPoint t P gh ≫ parameters (Polynomial ℂ) n ≫ pairToSpec (Polynomial ℂ) n =
      pencilEvaluation t := by
  rw [pencilAmbientPoint_pair_assoc, pencilEvaluation_pairToSpec]

/-- The first inverse matrix read at an ambient pencil point. -/
@[reassoc]
theorem pencilAmbientPoint_inverse₂ {n : ℕ} (t : ℂ) (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilAmbientPoint t P gh ≫ matrix₂ (Polynomial ℂ) n ≫
      (GrpObj.inv (X := GLOver (Polynomial ℂ) n)).left = pencilMatrixPoint t gh.1⁻¹ := by
  rw [matrix₂, Category.assoc, pencilAmbientPoint_pair_assoc,
    pencilEvaluation_matrix₂_assoc, pencilMatrixPoint_inv]

/-- The second inverse matrix read at an ambient pencil point. -/
@[reassoc]
theorem pencilAmbientPoint_inverse₃ {n : ℕ} (t : ℂ) (P : CoordinateFlag ℂ n)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    pencilAmbientPoint t P gh ≫ matrix₃ (Polynomial ℂ) n ≫
      (GrpObj.inv (X := GLOver (Polynomial ℂ) n)).left = pencilMatrixPoint t gh.2⁻¹ := by
  rw [matrix₃, Category.assoc, pencilAmbientPoint_pair_assoc,
    pencilEvaluation_matrix₃_assoc, pencilMatrixPoint_inv]

end SchubertIntersections.AlgebraicIncidence
